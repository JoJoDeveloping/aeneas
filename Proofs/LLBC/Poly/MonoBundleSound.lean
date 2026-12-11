import Proofs.LLBC.Poly.MonoSoundMain
import Proofs.LLBC.Poly.MonoPromotedSound
import Proofs.LLBC.Poly.ReprInversion

/-!
# Relational Lowering Soundness and Full `monomorphize?` Soundness (`LLBC.Poly.MonoBundleSound`)

1. **Section 1: Helpers** (`Except`, `ForIn`, `SpecMap`, `Std.HashMap`, `Std.HashSet`,
   and `MonoTables.FnsDefined`).
2. **Section 2: Relational Lowering Soundness (`*_sound`)** linking the computable lowering
   functions (`resolveCallee?`, `lowerConst?`, `lowerPlace?`, `lowerValueList?`, `lowerValue?`,
   `lowerStmt?`, `lowerArg?`, `lowerArgsAndRet?`, `lowerTerm?`, `instantiatePolyFunction?`)
   to the relational judgments (`CalleeInst`, `ConstInst`, `PlaceInst`, `ValueListInst`,
   `ValueInst`, `ArgInst`, `StmtInst`, `TermInst`, `BlockInst`, `StandardFunInst`, `FunInst`).
3. **Section 3: Worklist-Head Equivalence and `WorklistStepInv`** for `instantiateFunction?`.
4. **Section 4: `PolyBundle.IdsWf`, `MonoBundleSound`, `monomorphize?_sound_full`, and
   `OracleValid.of_monomorphize?`**.
-/

namespace MiniRust.Poly

mutual
  def PolyPlaceExpr.noTypedGetDisc : PolyPlaceExpr → Bool
    | .Local _ | .Global _ _ _ => true
    | .Deref operand _ => operand.noTypedGetDisc
    | .Field root _ | .Downcast root _ _ => root.noTypedGetDisc
    | .Index root index => root.noTypedGetDisc && index.noTypedGetDisc

  def PolyValueExpr.listNoTypedGetDisc : List PolyValueExpr → Bool
    | [] => true
    | v :: vs => v.noTypedGetDisc && PolyValueExpr.listNoTypedGetDisc vs

  def PolyValueExpr.noTypedGetDisc : PolyValueExpr → Bool
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => true
    | .Tuple elems _ => PolyValueExpr.listNoTypedGetDisc elems
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => v.noTypedGetDisc
    | .GetDiscriminant _ (some _) => false
    | .GetDiscriminant place none | .Load place | .AddrOf place _ => place.noTypedGetDisc
    | .BinOp _ l r => l.noTypedGetDisc && r.noTypedGetDisc
end

def PolyStatement.noTypedGetDisc : PolyStatement → Bool
  | .Assign dest src => dest.noTypedGetDisc && src.noTypedGetDisc
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p => p.noTypedGetDisc
  | .StorageLive _ | .StorageDead _ => true

def PolyStatement.isPureStandard : PolyStatement → Bool
  | .Assign dest src => dest.noTypedGetDisc && src.noTypedGetDisc
  | .PlaceMention p | .SetDiscriminant p _ _ | .Deinit p => p.noTypedGetDisc
  | .Validate (.Local _) false => false
  | .Validate p true => p.noTypedGetDisc
  | .Validate p false => p.noTypedGetDisc
  | .StorageLive _ | .StorageDead _ => true

def PolyArgumentExpr.noTypedGetDisc : PolyArgumentExpr → Bool
  | .ByValue v => v.noTypedGetDisc
  | .InPlace p => p.noTypedGetDisc

def PolyTerminator.noTypedGetDisc : PolyTerminator → Bool
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => true
  | .Switch val _ _ | .StartUnwind val _ => val.noTypedGetDisc
  | .Intrinsic _ args ret _ => PolyValueExpr.listNoTypedGetDisc args && ret.noTypedGetDisc
  | .Call _ _ args ret _ _ => args.all PolyArgumentExpr.noTypedGetDisc && ret.noTypedGetDisc
  | .CallIndirect fnVal _ args ret _ _ =>
    fnVal.noTypedGetDisc && args.all PolyArgumentExpr.noTypedGetDisc && ret.noTypedGetDisc
  | .Drop place _ _ _ _ _ packedSub? _ =>
    place.noTypedGetDisc && (match packedSub? with | some (b, _, _) => b.noTypedGetDisc | none => true)

def PolyTerminator.isPureStandard : PolyTerminator → Bool
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => true
  | .Switch val _ _ | .StartUnwind val _ => val.noTypedGetDisc
  | .Intrinsic _ args ret _ => PolyValueExpr.listNoTypedGetDisc args && ret.noTypedGetDisc
  | .Call (.Trait _ _ _ _ _ _) _ _ _ _ _ => false
  | .Call _ _ args ret _ _ => args.all PolyArgumentExpr.noTypedGetDisc && ret.noTypedGetDisc
  | .CallIndirect fnVal _ args ret _ _ =>
    fnVal.noTypedGetDisc && args.all PolyArgumentExpr.noTypedGetDisc && ret.noTypedGetDisc
  | .Drop _ _ _ _ _ _ _ _ => false

def PolyBasicBlock.isPureStandard (blk : PolyBasicBlock) : Bool :=
  blk.statements.all PolyStatement.isPureStandard && blk.terminator.isPureStandard

def PolyFunction.isPureStandard (pf : PolyFunction) : Bool :=
  pf.blocks.all (fun p => p.2.isPureStandard)

end MiniRust.Poly

namespace LLBC.Poly

open MiniRust.Poly
open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Section 1: Helpers -/

section Helpers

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

private theorem list_find?_reverse_map_snd_of_rel_mem_eqv {K V : Type}
    (eqv : K → K → Bool)
    (hsym : ∀ a b, eqv a b = true → eqv b a = true)
    (htrans : ∀ a b c, eqv a b = true → eqv b c = true → eqv a c = true)
    (l : List (K × V)) (k k' : K) (v : V)
    (hpw : l.Pairwise (fun a b => eqv a.1 b.1 = false))
    (hmem : (k', v) ∈ l) (hbeq : eqv k' k = true) :
    (l.reverse.find? (fun p => eqv p.1 k)).map Prod.snd = some v := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhd, htl⟩
    rw [List.reverse_cons, List.find?_append]
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst hhead
      have hnone : tl.reverse.find? (fun p => eqv p.1 k) = none := by
        cases hf : tl.reverse.find? (fun p => eqv p.1 k) with
        | none => rfl
        | some p =>
          have hp_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
          have hp_pred : eqv p.1 k = true := by simpa using List.find?_some hf
          have hfalse : eqv k' p.1 = false := hhd p hp_mem
          have htrue : eqv k' p.1 = true := htrans k' k p.1 hbeq (hsym p.1 k hp_pred)
          rw [hfalse] at htrue; cases htrue
      rw [hnone]
      simp [hbeq]
    · have hrec := ih htl htail
      cases hf : tl.reverse.find? (fun p => eqv p.1 k) with
      | none => rw [hf] at hrec; cases hrec
      | some p => rw [hf] at hrec; simpa using hrec

theorem list_forIn_foldl_except {α β : Type} (xs : List α) (init bFinal : β)
    (step : β → α → β)
    (h : ForIn.forIn xs init (fun a b => (pure (ForInStep.yield (step b a)) : Except String (ForInStep β))) = .ok bFinal) :
    bFinal = xs.foldl step init := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h.symm
  | cons x rest ih =>
    rw [List.forIn_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    exact ih (step init x) h

theorem list_forIn_id_inv {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b →
      match f a b with | .done b' => P b' | .yield b' => P b') :
    P (Id.run (ForIn.forIn xs init f)) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, Id.run, pure]
    exact hInit
  | cons x rest ih =>
    simp only [Id.run] at ih ⊢
    rw [List.forIn_cons]
    simp only [bind, pure]
    have hx := hStep x (List.mem_cons_self ..) init hInit
    cases hfx : f x init with
    | done b' =>
      rw [hfx] at hx
      exact hx
    | yield b' =>
      rw [hfx] at hx
      exact ih b' hx (fun a ha b hb => hStep a (List.mem_cons_of_mem _ ha) b hb)

theorem specMap_insert_loop_get {K V α : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (mkK : Nat → K)
    (hmk : ∀ n1 n2, n1 < UInt32.size → n2 < UInt32.size → n1 ≠ n2 → mkK n1 ≠ mkK n2)
    (xs : List (Nat × α)) (hnodup : (xs.map Prod.fst).Nodup) (hlt : ∀ p ∈ xs, p.1 < UInt32.size)
    (f : α → Except String V) (init mFinal : SpecMap K V)
    (hRun : ForIn.forIn xs init (fun (p : Nat × α) (m : SpecMap K V) => do
      let v ← f p.2
      pure (ForInStep.yield (m.insert (mkK p.1) v).2)) = .ok mFinal) :
    ∀ id a, (id, a) ∈ xs → ∃ v, f a = .ok v ∧ mFinal.get (mkK id) = some v := by
  induction xs generalizing init with
  | nil => intro _ _ hmem; cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨id0, a0⟩
    rw [List.forIn_cons] at hRun
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hRun
    obtain ⟨v0, hv0, hstep'⟩ := except_bind_ok hstep
    have hstep'' := except_pure_ok_eq hstep'
    cases hstep''
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hlt0 : id0 < UInt32.size := hlt (id0, a0) (List.mem_cons_self ..)
    have hltTl : ∀ p ∈ tl, p.1 < UInt32.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hPres : ∀ (ys : List (Nat × α)) (m0 m1 : SpecMap K V) (k : K),
        (∀ p ∈ ys, mkK p.1 ≠ k) →
        ForIn.forIn ys m0 (fun (p : Nat × α) (m : SpecMap K V) => do
          let v ← f p.2
          pure (ForInStep.yield (m.insert (mkK p.1) v).2)) = .ok m1 →
        m1.get k = m0.get k := by
      intro ys
      induction ys with
      | nil =>
        intro m0 m1 k _ hr
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hr
        subst hr; rfl
      | cons y ytl iy =>
        intro m0 m1 k hne hr
        rcases y with ⟨yid, ya⟩
        rw [List.forIn_cons] at hr
        obtain ⟨ys1, hys1, hrest1⟩ := except_bind_ok hr
        obtain ⟨vy, _, hys1'⟩ := except_bind_ok hys1
        have hys1'' := except_pure_ok_eq hys1'
        cases hys1''
        rw [iy _ m1 k (fun p hp => hne p (List.mem_cons_of_mem _ hp)) hrest1]
        exact specMap_get_insert_ne m0 (hne (yid, ya) (List.mem_cons_self ..)) vy
    intro id a hmem
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      refine ⟨v0, hv0, ?_⟩
      rw [hPres tl (init.insert (mkK id0) v0).2 mFinal (mkK id0) _ hrest]
      · exact specMap_get_insert_self init (mkK id0) v0
      · intro p hp
        have hne : p.1 ≠ id0 := fun hpeq =>
          hnodup.1 (by rw [← hpeq]; exact List.mem_map_of_mem (f := Prod.fst) hp)
        exact hmk p.1 id0 (hltTl p hp) hlt0 hne
    · exact ih hnodup.2 hltTl (init.insert (mkK id0) v0).2 hrest id a htl

private theorem specMap_insert_prod_loop_get {K V α S : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (mkK : Nat → K)
    (hmk : ∀ n1 n2, n1 < UInt32.size → n2 < UInt32.size → n1 ≠ n2 → mkK n1 ≠ mkK n2)
    (xs : List (Nat × α)) (hnodup : (xs.map Prod.fst).Nodup) (hlt : ∀ p ∈ xs, p.1 < UInt32.size)
    (f : α → Except String V)
    (step : (Nat × α) → SpecMap K V × S → Except String (ForInStep (SpecMap K V × S)))
    (hStep : ∀ p acc stp, step p acc = .ok stp → ∃ v sNext,
      f p.2 = .ok v ∧ stp = ForInStep.yield ((acc.1.insert (mkK p.1) v).2, sNext))
    (init : SpecMap K V) (s0 : S)
    (resFinal : SpecMap K V × S)
    (hRun : ForIn.forIn xs (init, s0) step = .ok resFinal) :
    ∀ id a, (id, a) ∈ xs → ∃ v, f a = .ok v ∧ resFinal.1.get (mkK id) = some v := by
  induction xs generalizing init s0 with
  | nil => intro _ _ hmem; cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨id0, a0⟩
    rw [List.forIn_cons] at hRun
    obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hRun
    obtain ⟨v0, s0Next, hv0, hstpEq⟩ := hStep (id0, a0) (init, s0) stp hstp
    cases hstpEq
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hlt0 : id0 < UInt32.size := hlt (id0, a0) (List.mem_cons_self ..)
    have hltTl : ∀ p ∈ tl, p.1 < UInt32.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hPres : ∀ (ys : List (Nat × α)) (m0 m1 : SpecMap K V) (sInit sFinal : S) (k : K),
        (∀ p ∈ ys, mkK p.1 ≠ k) →
        ForIn.forIn ys (m0, sInit) step = .ok (m1, sFinal) →
        m1.get k = m0.get k := by
      intro ys
      induction ys with
      | nil =>
        intro m0 m1 sInit sFinal k _ hr
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, _⟩; rfl
      | cons y ytl iy =>
        intro m0 m1 sInit sFinal k hne hr
        rcases y with ⟨yid, ya⟩
        rw [List.forIn_cons] at hr
        obtain ⟨ys1, hys1, hrest1⟩ := except_bind_ok hr
        obtain ⟨vy, syNext, _, hys1Eq⟩ := hStep (yid, ya) (m0, sInit) ys1 hys1
        cases hys1Eq
        rw [iy _ m1 syNext sFinal k (fun p hp => hne p (List.mem_cons_of_mem _ hp)) hrest1]
        exact specMap_get_insert_ne m0 (hne (yid, ya) (List.mem_cons_self ..)) vy
    intro id a hmem
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      refine ⟨v0, hv0, ?_⟩
      rw [hPres tl (init.insert (mkK id0) v0).2 resFinal.1 s0Next resFinal.2 (mkK id0) _ hrest]
      · exact specMap_get_insert_self init (mkK id0) v0
      · intro p hp
        have hne : p.1 ≠ id0 := fun hpeq =>
          hnodup.1 (by rw [← hpeq]; exact List.mem_map_of_mem (f := Prod.fst) hp)
        exact hmk p.1 id0 (hltTl p hp) hlt0 hne
    · exact ih hnodup.2 hltTl (init.insert (mkK id0) v0).2 s0Next hrest id a htl

/-- Every key in `tbl.fnOfKey` maps to a defined `Function` in `prog.functions`. -/
def MonoTables.FnsDefined (prog : Program) (tbl : MonoTables) : Prop :=
  ∀ key fnName, tbl.fnOfKey key = some fnName → ∃ fn, prog.functions.get fnName = some fn

theorem internVTable?_mem_assigned (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
    (h : internVTable? T bundle globalId vtEnv st fuel = .ok (vtName, st')) :
    ∃ pk, (pk == ({ globalId, env := vtEnv } : VTableMonoKey)) = true ∧
      (pk, vtName) ∈ st'.vtableAssigned := by
  cases fuel with
  | zero =>
    unfold internVTable? at h
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    cases h
  | succ fuel' =>
    unfold internVTable? at h; dsimp only at h
    cases hfind : st.vtableAssigned.find? (fun p => p.1 == ({ globalId, env := vtEnv } : VTableMonoKey)) with
    | some p =>
      rw [hfind] at h
      rcases p with ⟨pk, pv⟩
      have h' := except_pure_ok_eq h
      cases h'
      have hpred := List.find?_some hfind
      exact ⟨pk, hpred, List.mem_of_find?_eq_some hfind⟩
    | none =>
      rw [hfind] at h; try dsimp only at h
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
      obtain ⟨selfDestructRef?, _, h⟩ := except_bind_ok h
      try dsimp only at h
      let key : VTableMonoKey := { globalId, env := vtEnv }
      let vtN : VTableName := ⟨mkName st.nextVTableId⟩
      let curSt : MonoState := {
        st with
          vtableAssigned := (key, vtN) :: st.vtableAssigned
          nextVTableId := st.nextVTableId + 1
      }
      obtain ⟨loop1Res, hfor1, h⟩ := except_bind_ok h
      obtain ⟨loop2Res, hfor2, hret⟩ := except_bind_ok h
      have hret' := except_pure_ok_eq hret
      cases hret'
      have hraw1 : MonoState.RawSub curSt loop1Res.1 := by
        refine list_forIn_except_rel vt.methods (curSt, SpecMap.empty) loop1Res _
          (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
          (fun b => MonoState.RawSub.refl b.1)
          (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
          (fun _ _ b step hstep => by
            try dsimp only at hstep
            obtain ⟨⟨fnName, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
            have hs' := except_pure_ok_eq hs; cases hs'
            exact resolveCallee?_rawSub T bundle vtEnv _ b.1 nxtSt fnName hc)
          hfor1
      have hraw2 : MonoState.RawSub loop1Res.1 loop2Res.1 := by
        refine list_forIn_except_rel vt.superSlots loop1Res loop2Res _
          (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
          (fun b => MonoState.RawSub.refl b.1)
          (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
          (fun ss _ b step hstep => by
            cases htgt : ss.target with
            | Global gid tArgs cArgs trArgs =>
              rw [htgt] at hstep; try dsimp only at hstep
              obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
              obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
              obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
              obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
              try dsimp only at hrest
              have hrest' := except_pure_ok_eq hrest; cases hrest'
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
                  have hrest' := except_pure_ok_eq hrest; cases hrest'
                  exact MonoState.RawSub.trans
                    (internVTable?_rawSub T bundle sVtGid _ b.1 nxtSt superVtName fuel' hsubTgt)
                    (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt)
                | none =>
                  rw [hvgi] at hstep
                  obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                  try dsimp only at hrest
                  have hrest' := except_pure_ok_eq hrest; cases hrest'
                  exact MonoState.RawSub.trans
                    (internSynthesizedVTable?_rawSub T bundle sImplId _ b.1 nxtSt superVtName fuel' hsubTgt)
                    (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt)
              | Builtin sTid _ _ =>
                obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                try dsimp only at hrest
                have hrest' := except_pure_ok_eq hrest; cases hrest'
                exact MonoState.RawSub.trans
                  (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? b.1 nxtSt superVtName hsubTgt)
                  (internSuperVTableGetter?_rawSub superVtName ss.superTraitId nxtSt)
              | _ =>
                obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth)
          hfor2
      have hraw := MonoState.RawSub.trans hraw1 hraw2
      rcases hraw.vt_ext with ⟨pref, hp⟩
      refine ⟨key, beq_self_eq_true key, ?_⟩
      change (key, vtN) ∈ loop2Res.1.vtableAssigned
      rw [hp]
      exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))

theorem internSynthesizedVTable?_mem_assigned (T : Type) [Target T] (bundle : PolyBundle)
    (implId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
    (h : internSynthesizedVTable? T bundle implId vtEnv st fuel = .ok (vtName, st')) :
    ∃ pk, (pk == (implId, vtEnv)) = true ∧ (pk, vtName) ∈ st'.synthVTables := by
  cases fuel with
  | zero =>
    unfold internSynthesizedVTable? at h
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    cases h
  | succ fuel' =>
    unfold internSynthesizedVTable? at h; dsimp only at h
    cases hfind : st.synthVTables.find? (fun p => p.1 == (implId, vtEnv)) with
    | some p =>
      rw [hfind] at h
      rcases p with ⟨pk, pv⟩
      have h' := except_pure_ok_eq h
      cases h'
      have hpred := List.find?_some hfind
      exact ⟨pk, hpred, List.mem_of_find?_eq_some hfind⟩
    | none =>
      rw [hfind] at h; try dsimp only at h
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
        obtain ⟨selfDestructRef?, _, h⟩ := except_bind_ok h
        try dsimp only at h
        let key := (implId, vtEnv)
        let vtN : VTableName := ⟨mkName st.nextVTableId⟩
        let curSt : MonoState := {
          st with
            synthVTables := (key, vtN) :: st.synthVTables
            nextVTableId := st.nextVTableId + 1
        }
        obtain ⟨loopRes, hforIn, hret⟩ := except_bind_ok h
        have hret' := except_pure_ok_eq hret
        cases hret'
        have hraw : MonoState.RawSub curSt loopRes.1 := by
          refine list_forIn_except_rel (td.vtableMethodSlots.getD (List.range td.methods.length))
            (curSt, SpecMap.empty) loopRes _
            (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
            (fun b => MonoState.RawSub.refl b.1)
            (fun a b c h1 h2 => MonoState.RawSub.trans h1 h2)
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
                      cases himp2 : timpl.impliedTraitRefs[supSlot.2.1]?
                      · rw [himp2] at hstep; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstep; cases hstep
                      · rw [himp2] at hstep; try dsimp only at hstep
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
                              (internSuperVTableGetter?_rawSub superVtName supSlot.2.2 nxtSt)
                          | none =>
                            rw [hvgi] at hstep
                            obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                            try dsimp only at hrest
                            obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                            have hfn' := except_pure_ok_eq hfn; cases hfn'
                            have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                            exact MonoState.RawSub.trans
                              (internSynthesizedVTable?_rawSub T bundle sImplId _ b.1 nxtSt superVtName fuel' hsubTgt)
                              (internSuperVTableGetter?_rawSub superVtName supSlot.2.2 nxtSt)
                        | Builtin sTid _ _ =>
                          obtain ⟨⟨superVtName, nxtSt⟩, hsubTgt, hrest⟩ := except_bind_ok hstep
                          try dsimp only at hrest
                          obtain ⟨_, hfn, hrest2⟩ := except_bind_ok hrest
                          have hfn' := except_pure_ok_eq hfn; cases hfn'
                          have hrest2' := except_pure_ok_eq hrest2; cases hrest2'
                          exact MonoState.RawSub.trans
                            (internBuiltinSizedVTable?_rawSub T bundle sTid rSelf selfDestructRef? b.1 nxtSt superVtName hsubTgt)
                            (internSuperVTableGetter?_rawSub superVtName supSlot.2.2 nxtSt)
                        | _ =>
                          obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
                  · simp only [hdrop, ↓reduceIte] at hstep
                    cases hsd2 : selfDestructRef?
                    · rw [hsd2] at hstep
                      obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
                    · rw [hsd2] at hstep; try dsimp only at hstep
                      obtain ⟨⟨fnName, nxtSt⟩, hd, hs⟩ := except_bind_ok hstep
                      obtain ⟨_, hfn, hs2⟩ := except_bind_ok hs
                      have hfn' := except_pure_ok_eq hfn; cases hfn'
                      have hs2' := except_pure_ok_eq hs2; cases hs2'
                      exact internDropShimForDestruct?_rawSub T bundle td.id rSelf _ b.1 nxtSt fnName hd
                · simp only [hnone, ↓reduceIte] at hstep
                  cases hmf : timpl.methods.find? (fun p => p.1 == slotIdx)
                  · rw [hmf] at hstep
                    obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
                  · rw [hmf] at hstep; try dsimp only at hstep
                    obtain ⟨⟨fnName, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
                    obtain ⟨_, hfn, hs2⟩ := except_bind_ok hs
                    have hfn' := except_pure_ok_eq hfn; cases hfn'
                    have hs2' := except_pure_ok_eq hs2; cases hs2'
                    exact internVTableMethodShim?_rawSub T bundle td slotIdx vtEnv _ b.1 nxtSt fnName hc
              · rw [hvm] at hstep; try dsimp only at hstep
                rename_i mpair
                cases hmf : timpl.methods.find? (fun p => p.1 == mpair.1)
                · rw [hmf] at hstep
                  obtain ⟨_, hth, _⟩ := except_bind_ok hstep
                  simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
                · rw [hmf] at hstep; try dsimp only at hstep
                  obtain ⟨⟨fnName, nxtSt⟩, hc, hs⟩ := except_bind_ok hstep
                  obtain ⟨_, hfn, hs2⟩ := except_bind_ok hs
                  have hfn' := except_pure_ok_eq hfn; cases hfn'
                  have hs2' := except_pure_ok_eq hs2; cases hs2'
                  exact internVTableMethodShim?_rawSub T bundle td mpair.1 vtEnv _ b.1 nxtSt fnName hc)
            hforIn
        rcases hraw.synth_ext with ⟨pref, hp⟩
        refine ⟨key, beq_self_eq_true key, ?_⟩
        change (key, vtN) ∈ loopRes.1.synthVTables
        rw [hp]
        exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))

theorem internStaticInitAddr?_mem (T : Type) [Target T] (bundle : PolyBundle)
    (gid : Nat) (inStaticInit : Bool) (st st' : MonoState) (fnName : FnName)
    (h : internStaticInitAddr? T bundle gid inStaticInit st = .ok (fnName, st')) :
    ((gid, inStaticInit), fnName) ∈ st'.staticInitAddrs := by
  unfold internStaticInitAddr? at h
  cases hfind : st.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) with
  | some p =>
    rw [hfind] at h; dsimp only at h
    have h' := except_pure_ok_eq h; cases h'
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rcases p with ⟨pk, pv⟩; dsimp only at hpred; subst hpred; exact hmem
  | none =>
    rw [hfind] at h; dsimp only at h
    by_cases hIn : inStaticInit = true
    · subst hIn
      simp (config := { zeta := false }) only [↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact List.mem_cons_self ..
    · have hInF : inStaticInit = false := by cases inStaticInit <;> simp_all
      subst hInF
      simp (config := { zeta := false }) only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      split at h <;> try (cases h; done)
      have h' := except_pure_ok_eq h; cases h'
      exact List.mem_cons_self ..

end Helpers

/-! ## Section 2: Relational Lowering Soundness (`*_sound`) -/

section LoweringSound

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

private theorem internBuiltinCopyClone?_tbl {T : Type} [Target T] {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables}
    (isCloneFrom : Bool) (rSelf : ResolvedTy) (st : MonoState)
    (hwf : MonoState.Wf T bundle st)
    (hfit : MonoIdsFit (internBuiltinCopyClone? isCloneFrom rSelf st).2)
    (hemb : MonoTables.Embedded (internBuiltinCopyClone? isCloneFrom rSelf st).2 prog tbl) :
    tbl.builtinCopyClone isCloneFrom rSelf = some (internBuiltinCopyClone? isCloneFrom rSelf st).1 := by
  have hwf' := (internBuiltinCopyClone?_sub_wf isCloneFrom rSelf st hwf hfit).2
  apply hemb.builtinCopyClone_sub
  unfold internBuiltinCopyClone? at hwf' ⊢
  dsimp only at hwf' ⊢
  cases hfind : st.builtinCopyClones.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf) with
  | some p =>
    dsimp only
    exact list_find?_reverse_map_snd_of_rel_mem_eqv
      (fun a b : Bool × ResolvedTy => a.1 == b.1 && a.2.beqExact b.2)
      (fun a b hab => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hab ⊢
        exact ⟨hab.1.symm, resolvedTy_beqExact_symm hab.2⟩)
      (fun a b c hab hbc => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
        exact ⟨hab.1.trans hbc.1, resolvedTy_beqExact_trans hab.2 hbc.2⟩)
      st.builtinCopyClones (isCloneFrom, rSelf) p.1 p.2
      hwf.builtinCopyClones_beq_pw (List.mem_of_find?_eq_some hfind) (by simpa using List.find?_some hfind)
  | none =>
    dsimp only
    rw [hfind] at hwf'
    dsimp only at hwf'
    exact list_find?_reverse_map_snd_of_rel_mem_eqv
      (fun a b : Bool × ResolvedTy => a.1 == b.1 && a.2.beqExact b.2)
      (fun a b hab => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hab ⊢
        exact ⟨hab.1.symm, resolvedTy_beqExact_symm hab.2⟩)
      (fun a b c hab hbc => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
        exact ⟨hab.1.trans hbc.1, resolvedTy_beqExact_trans hab.2 hbc.2⟩)
      (((isCloneFrom, rSelf), ⟨mkName st.nextFnId⟩) :: st.builtinCopyClones)
      (isCloneFrom, rSelf) (isCloneFrom, rSelf) ⟨mkName st.nextFnId⟩
      hwf'.builtinCopyClones_beq_pw (List.mem_cons_self ..) (by simp [resolvedTy_beqExact_self])

theorem resolveCalleeFull?_sound_mono {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee} {key : MonoKey}
    {st st' : MonoState} {fnName : FnName}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hKeyCyc : EnvNoCycleStubs key.env) (hKeyNorm : EnvDynKeysNorm key.env)
    (hres : resolveCalleeFull? T bundle env callee = .ok (.mono key))
    (hint : internInst st key = (fnName, st')) :
    CalleeInst T bundle prog tbl env callee (some fnName) := by
  have hfit' : MonoIdsFit (internInst st key).2 := by rw [hint]; exact hfit
  have hsub := internInst_sub_wf st key hwf hfit' hKeyCyc hKeyNorm
  rw [hint] at hsub
  rcases hsub with ⟨_, hwf', pk, hpred, hmem⟩
  have hfindRev : (st'.assigned.reverse.find? (fun p => p.1 == key)).map Prod.snd = some fnName :=
    list_find?_reverse_map_snd_of_beq_mem_eqv st'.assigned key pk fnName
      hwf'.assigned_beq_pw hmem hpred
  have htbl : tbl.fnOfKey key = some fnName := hemb.fn_sub key fnName hfindRev
  rcases hfns key fnName htbl with ⟨fn, hfn⟩
  exact CalleeInst.mono callee key fnName fn hres htbl hfn

theorem resolveCalleeFull?_sound_dyn {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee}
    {tid : Nat} {dynTys : List ResolvedTy} {dynConsts : List Int} {methodId : Nat}
    {mCallTys : List ResolvedTy} {mCallConsts : List Int} {mCallTrs : List ResolvedTraitRef}
    {dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy)}
    {dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo)}
    {dynSuperPath : List Nat}
    {dynAssocArgKeys : List (Option DynTraitArgKey)}
    {dynAssocValKeys : List NominalTyKey}
    {dynNonSelfArgKey? : Option DynTraitArgKey}
    {st st' : MonoState} {fnName : FnName}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl)
    (hres : resolveCalleeFull? T bundle env callee =
      .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?))
    (hdyn : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st =
      .ok (fnName, none, st')) :
    CalleeInst T bundle prog tbl env callee (some fnName) := by
  rcases internDynDispatchTrampoline?_sub_wf T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
      st st' fnName none hwf hfit hdyn
    with ⟨_, _, ⟨fn, hfnSt⟩⟩
  have hfnProg : prog.functions.get fnName = some fn := hemb.funs_sub fnName fn hfnSt
  exact CalleeInst.dynDispatch callee tid dynTys dynConsts methodId mCallTys mCallConsts
    mCallTrs dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
    fnName fn hres
    ⟨st, st', hwf.dynTramp_nodup, hdyn, hemb⟩ hfnProg

theorem resolveCalleeFull?_sound_static {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee}
    {gid : Nat} {gTy : Ty} {st st' : MonoState} {fnName : FnName}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl)
    (hres : resolveCalleeFull? T bundle env callee = .ok (.staticGlobalGetter gid gTy))
    (hint : internStaticGlobalGetter? gid gTy st = (fnName, st')) :
    CalleeInst T bundle prog tbl env callee (some fnName) := by
  have hfit' : MonoIdsFit (internStaticGlobalGetter? gid gTy st).2 := by rw [hint]; exact hfit
  have hsub := internStaticGlobalGetter?_sub_wf gid gTy st hwf hfit'
  rw [hint] at hsub
  rcases hsub with ⟨_, hwf', hmem, ⟨fn, hfnSt⟩, hgid⟩
  have hfindRev : (st'.staticGlobalGetters.reverse.find? (fun p => p.1 == (gid, gTy))).map Prod.snd = some fnName :=
    (list_find?_reverse_map_snd_iff st'.staticGlobalGetters hwf'.staticGetters_nodup (gid, gTy) fnName).mpr hmem
  have hstatic : tbl.staticGetter gid gTy = some fnName := hemb.static_sub gid gTy fnName hfindRev
  rcases hemb.used_globals_sub gid hgid with ⟨gName, hgTbl, hgEq⟩
  have hfnProg : prog.functions.get fnName = some fn := hemb.funs_sub fnName fn hfnSt
  exact CalleeInst.staticGlobalGetter callee gid gTy fnName fn gName hres hstatic hgTbl hgEq hfnProg

theorem resolveCalleeFull?_sound_staticInitAddr {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee}
    {gid : Nat} {st st' : MonoState} {fnName : FnName}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (hres : resolveCalleeFull? T bundle env callee = .ok (.staticInitAddr gid))
    (hint : internStaticInitAddr? T bundle gid false st = .ok (fnName, st')) :
    CalleeInst T bundle prog tbl env callee (some fnName) := by
  have hwf' := (internStaticInitAddr?_sub_wf T bundle gid false st st' fnName hwf hfit hOracle hint).2
  have hmem := internStaticInitAddr?_mem T bundle gid false st st' fnName hint
  have hfindRev : (st'.staticInitAddrs.reverse.find? (fun p => p.1 == (gid, false))).map Prod.snd = some fnName :=
    (list_find?_reverse_map_snd_iff st'.staticInitAddrs hwf'.staticInitAddrs_nodup (gid, false) fnName).mpr hmem
  have htbl : tbl.staticInitAddr gid false = some fnName := hemb.staticInitAddr_sub gid false fnName hfindRev
  obtain ⟨fn, hfnSt⟩ := hwf'.staticInitAddrs_funs ((gid, false), fnName) hmem
  have hfnProg : prog.functions.get fnName = some fn := hemb.funs_sub fnName fn hfnSt
  exact CalleeInst.staticInitAddr callee gid fnName fn hres htbl
    ⟨st, st', hwf.toCachesCoherent, hProm, hfit.prom_lt, hint, hemb⟩ hfnProg

theorem resolveCallee?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee}
    {st st' : MonoState} {fnName : FnName}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : resolveCallee? T bundle env callee st = .ok (fnName, st')) :
    CalleeInst T bundle prog tbl env callee (some fnName) := by
  unfold resolveCallee? at h; try dsimp only at h
  obtain ⟨rc, hrc, h⟩ := except_bind_ok h
  cases rc with
  | noopDestruct =>
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | mono key =>
    have h' := except_pure_ok_eq h
    have ⟨hKeyCyc, hKeyNorm⟩ :=
      resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle env hEnvCyc hEnvNorm callee key hrc
    exact resolveCalleeFull?_sound_mono hwf hfit hemb hfns hKeyCyc hKeyNorm hrc h'
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    obtain ⟨⟨fnName', byValRawRecvTy?, st1⟩, hd, h⟩ := except_bind_ok h
    cases byValRawRecvTy? with
    | none =>
      simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] at h
      have h' := except_pure_ok_eq h; cases h'
      exact resolveCalleeFull?_sound_dyn hwf hfit hemb hrc hd
    | some _ =>
      simp only [Option.isSome, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      cases h
  | builtinCopyClone isCloneFrom rSelf =>
    have h' := except_pure_ok_eq h
    have hfnEq : (internBuiltinCopyClone? isCloneFrom rSelf st).1 = fnName := congrArg Prod.fst h'
    have hstEq : (internBuiltinCopyClone? isCloneFrom rSelf st).2 = st' := congrArg Prod.snd h'
    have hfit' : MonoIdsFit (internBuiltinCopyClone? isCloneFrom rSelf st).2 := by rw [hstEq]; exact hfit
    have hemb' : MonoTables.Embedded (internBuiltinCopyClone? isCloneFrom rSelf st).2 prog tbl := by
      rw [hstEq]; exact hemb
    have htbl := internBuiltinCopyClone?_tbl isCloneFrom rSelf st hwf hfit' hemb'
    rw [hfnEq] at htbl
    have hintEq : internBuiltinCopyClone? isCloneFrom rSelf st = (fnName, st') :=
      Prod.ext hfnEq hstEq
    obtain ⟨fn, hfnSt⟩ := internBuiltinCopyClone?_fn_defined isCloneFrom rSelf st hwf
    rw [hfnEq, hstEq] at hfnSt
    have hfnProg : prog.functions.get fnName = some fn := hemb.funs_sub fnName fn hfnSt
    exact CalleeInst.builtinCopyClone callee isCloneFrom rSelf fnName fn hrc htbl
      ⟨st, st', hwf.builtinCopyClones_beq_pw, hintEq, hemb⟩ hfnProg
  | staticGlobalGetter gid gTy =>
    have h' := except_pure_ok_eq h
    exact resolveCalleeFull?_sound_static hwf hfit hemb hrc h'
  | staticInitAddr gid =>
    exact resolveCalleeFull?_sound_staticInitAddr hwf hfit hemb hOracle hProm hrc h

theorem lowerConst?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {c : PolyConst} {expectedTy : Ty}
    {st st' : MonoState} {ve : ValueExpr}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : lowerConst? T bundle env c expectedTy st = .ok (ve, st')) :
    ConstInst T bundle prog tbl env c expectedTy ve := by
  cases c with
  | Bool b =>
    unfold lowerConst? at h; cases h
    exact ConstInst.bool b expectedTy
  | Int v it =>
    unfold lowerConst? at h
    cases expectedTy with
    | PatternedPrim baseTy pat =>
      dsimp only at h
      have h' := except_pure_ok_eq h
      cases h'
      cases baseTy <;> exact ConstInst.intPatterned v it _ pat _ rfl
    | _ =>
      all_goals (
        dsimp only at h
        have h' := except_pure_ok_eq h
        cases h'
        exact ConstInst.intPlain v it _ (fun _ _ heq => by cases heq))
  | Var depth vid =>
    unfold lowerConst? at h; dsimp only at h
    cases hdep : (depth != 0)
    · simp only [hdep, Bool.false_eq_true, ↓reduceIte] at h
      have hdepth : depth = 0 := by
        cases depth with
        | zero => rfl
        | succ _ => simp at hdep
      subst hdepth
      cases hget : env.constArgs[vid]? with
      | none => rw [hget] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      | some n =>
        rw [hget] at h; dsimp only at h
        cases expectedTy with
        | Bool =>
          have h' := except_pure_ok_eq h; cases h'
          exact ConstInst.varBool vid n hget
        | PatternedPrim baseTy pat =>
          dsimp only at h
          have h' := except_pure_ok_eq h; cases h'
          cases baseTy <;> exact ConstInst.varPatterned vid n _ pat _ rfl hget
        | _ =>
          all_goals (
            dsimp only at h
            have h' := except_pure_ok_eq h; cases h'
            exact ConstInst.varNonBool vid n _ (by intro heq; cases heq) (fun _ _ heq => by cases heq) hget)
    · simp only [hdep, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | SizeOf pty =>
    unfold lowerConst? at h
    obtain ⟨sz, hsz, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ConstInst.sizeOf pty sz expectedTy hsz
  | AlignOf pty =>
    unfold lowerConst? at h
    obtain ⟨al, hal, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ConstInst.alignOf pty al expectedTy hal
  | OffsetOf adtTy vIdx? fIdx =>
    unfold lowerConst? at h
    obtain ⟨off, hoff, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ConstInst.offsetOf adtTy vIdx? fIdx off expectedTy hoff
  | TypeId _ | Unsupported _ =>
    unfold lowerConst? at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | FnPtr funId tArgs cArgs trArgs =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨⟨fnName, nxtSt⟩, hc, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ConstInst.fnPtr funId tArgs cArgs trArgs expectedTy fnName
      (resolveCallee?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hc)
  | TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨⟨fnName, nxtSt⟩, hc, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ConstInst.traitFnPtr tr mid tArgs cArgs trArgs selfTy? expectedTy fnName
      (resolveCallee?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hc)
  | PtrNoProvenance addr =>
    unfold lowerConst? at h; cases h
    exact ConstInst.ptrNoProv addr expectedTy
  | GlobalRef declId tArgs cArgs =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    have hrest : (if (expectedTy.metaKind != PointerMetaKind.None) = true then
        Except.error (toString "cannot load unsized GlobalRef #" ++ toString declId ++ toString " at type " ++ toString (repr expectedTy))
      else
        Except.ok (ValueExpr.Load (PlaceExpr.Deref (ValueExpr.Constant (Constant.GlobalPointer { name := { raw := mkName declId }, offset := Size.ZERO }) (Ty.Ptr (PtrType.Raw PointerMetaKind.None))) expectedTy),
          markGlobalUsed st declId)) = .ok (ve, st') := by
      cases hgf : bundle.globals.find? (·.id == declId) with
      | none => rw [hgf] at h; exact h
      | some g =>
        rw [hgf] at h
        cases htl : g.isThreadLocal
        · simp only [htl, Bool.false_eq_true, ↓reduceIte] at h; exact h
        · simp only [htl, ↓reduceIte] at h; cases h
    by_cases hmk : (expectedTy.metaKind != PointerMetaKind.None) = true
    · simp only [hmk, ↓reduceIte] at hrest; cases hrest
    · simp only [hmk, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩
      have hmkEq : expectedTy.metaKind = PointerMetaKind.None := by
        cases hmk' : expectedTy.metaKind <;> simp [hmk'] at hmk ⊢
      have hmem : declId ∈ (markGlobalUsed st declId).usedGlobals := by
        simp only [markGlobalUsed]; split
        · rename_i hc; exact List.contains_iff_mem.mp hc
        · exact List.mem_cons_self ..
      rcases hemb.used_globals_sub declId hmem with ⟨gName, hgTbl, hgEq⟩
      rw [hgEq] at hgTbl
      exact ConstInst.globalRef declId tArgs cArgs expectedTy ⟨mkName declId⟩ hmkEq hgTbl rfl
  | VTablePtr globalId tid tArgs cArgs trArgs =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨rTys, hrTys, h⟩ := except_bind_ok h
    obtain ⟨mConsts, hmConsts, h⟩ := except_bind_ok h
    obtain ⟨⟨rTrs, rTrParents⟩, hrTrs, h⟩ := except_bind_ok h
    obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    let vtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs, traitArgParents := rTrParents }
    have ⟨hVtCyc, hVtNorm⟩ :=
      env_noCycle_norm_of_withParents T bundle hOracle env hEnvCyc hEnvNorm mConsts hrTys hrTrs
    rcases internVTable?_sub_wf T bundle globalId vtEnv st nxtSt vtName 32 hwf hfit hOracle hVtCyc hVtNorm hv
      with ⟨_, hwf', hvCompl⟩
    rcases hvCompl with hmemP | ⟨vt, hvtSt⟩
    · cases hmemP
    · obtain ⟨pk, hbeq, hmemAss⟩ := internVTable?_mem_assigned T bundle globalId vtEnv st nxtSt vtName 32 hv
      have hfindRev : (nxtSt.vtableAssigned.reverse.find?
          (fun p => p.1 == ({ globalId, env := vtEnv } : VTableMonoKey))).map Prod.snd = some vtName :=
        list_find?_reverse_map_snd_of_beq_mem_eqv nxtSt.vtableAssigned _ pk vtName
          hwf'.vtAssigned_beq_pw hmemAss hbeq
      have hvtTbl := hemb.vt_sub _ vtName hfindRev
      have hvtProg := hemb.vtables_sub vtName vt hvtSt
      exact ConstInst.vtablePtr globalId tid tArgs cArgs trArgs
        vtEnv expectedTy vtName vt
        ⟨rTys, mConsts, rTrs, hrTys, hmConsts, Or.inr ⟨rTrParents, hrTrs⟩, rfl, rfl, rfl⟩ hvtTbl hvtProg
  | TraitVTablePtr trId tid =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨resolvedRef, hrr, h⟩ := except_bind_ok h
    have htrCyc := resolveTraitRef?_noCycleStubs T bundle hOracle env hEnvCyc trId 64 resolvedRef hrr
    have htrNorm := resolveTraitRef?_dynKeysNorm T bundle env hEnvNorm trId 64 resolvedRef hrr
    try dsimp only at h
    cases resolvedRef with
    | Impl implId implTys implConsts implTrs =>
      simp only [TraitRefAllTy, TraitRefDynKeysNorm] at htrCyc htrNorm
      obtain ⟨timpl, htimpl, h⟩ := except_bind_ok h
      try dsimp only at h
      let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      have hVtCyc : EnvNoCycleStubs vtEnv :=
        EnvNoCycleStubs.of_empty_parents rfl htrCyc.1 htrCyc.2 (fun _ h => nomatch h)
      have hVtNorm : EnvDynKeysNorm vtEnv :=
        EnvDynKeysNorm.of_empty_parents rfl htrNorm.1 htrNorm.2 (fun _ h => nomatch h)
      cases hvgi : timpl.vtableGlobalId with
      | some vtGid =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        rcases internVTable?_sub_wf T bundle vtGid vtEnv st nxtSt vtName 32 hwf hfit hOracle hVtCyc hVtNorm hv
          with ⟨_, hwf', hvCompl⟩
        rcases hvCompl with hmemP | ⟨vt, hvtSt⟩
        · cases hmemP
        · obtain ⟨pk, hbeq, hmemAss⟩ := internVTable?_mem_assigned T bundle vtGid vtEnv st nxtSt vtName 32 hv
          have hfindRev : (nxtSt.vtableAssigned.reverse.find?
              (fun p => p.1 == ({ globalId := vtGid, env := vtEnv } : VTableMonoKey))).map Prod.snd = some vtName :=
            list_find?_reverse_map_snd_of_beq_mem_eqv nxtSt.vtableAssigned _ pk vtName
              hwf'.vtAssigned_beq_pw hmemAss hbeq
          have hvtTbl := hemb.vt_sub _ vtName hfindRev
          have hvtProg := hemb.vtables_sub vtName vt hvtSt
          exact ConstInst.traitVtablePtrImpl trId tid implId vtEnv expectedTy vtGid vtName vt
            hrr ⟨timpl, htimpl, hvgi⟩ hvtTbl hvtProg
      | none =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        rcases internSynthesizedVTable?_sub_wf T bundle implId vtEnv st nxtSt vtName 32 hwf hfit hOracle hVtCyc hVtNorm hv
          with ⟨_, hwf', hvCompl⟩
        rcases hvCompl with hmemP | ⟨vt, hvtSt⟩
        · cases hmemP
        · obtain ⟨pk, hbeq, hmemAss⟩ := internSynthesizedVTable?_mem_assigned T bundle implId vtEnv st nxtSt vtName 32 hv
          letI : EquivBEq (Nat × MonoEnv) :=
            { symm := fun {a b} hab => by
                rcases a with ⟨n1, e1⟩; rcases b with ⟨n2, e2⟩
                change (n1 == n2 && e1 == e2) = true at hab
                simp only [Bool.and_eq_true] at hab
                change (n2 == n1 && e2 == e1) = true
                simp [BEq.symm hab.1, BEq.symm hab.2]
              trans := fun {a b c} hab hbc => by
                rcases a with ⟨n1, e1⟩; rcases b with ⟨n2, e2⟩; rcases c with ⟨n3, e3⟩
                change (n1 == n2 && e1 == e2) = true at hab
                change (n2 == n3 && e2 == e3) = true at hbc
                simp only [Bool.and_eq_true] at hab hbc
                change (n1 == n3 && e1 == e3) = true
                simp [BEq.trans hab.1 hbc.1, BEq.trans hab.2 hbc.2] }
          have hfindRev : (nxtSt.synthVTables.reverse.find?
              (fun p => p.1 == (implId, vtEnv))).map Prod.snd = some vtName :=
            list_find?_reverse_map_snd_of_beq_mem_eqv nxtSt.synthVTables (implId, vtEnv) pk vtName
              hwf'.synthVt_beq_pw hmemAss hbeq
          have hvtTbl := hemb.synth_sub implId vtEnv vtName hfindRev
          have hvtProg := hemb.vtables_sub vtName vt hvtSt
          exact ConstInst.traitVtablePtrSynth trId tid implId vtEnv expectedTy vtName vt
            hrr ⟨timpl, htimpl, hvgi⟩ hvtTbl hvtProg
    | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | TraitConst trId cid =>
    unfold lowerConst? at h; try dsimp only at h
    obtain ⟨resolvedRef, hrr, h⟩ := except_bind_ok h
    try dsimp only at h
    cases resolvedRef with
    | Impl implId implTys implConsts implTrs =>
      obtain ⟨timpl, htimpl, h⟩ := except_bind_ok h
      try dsimp only at h
      cases hcf : timpl.consts.find? (fun p => p.1 == cid) with
      | none => rw [hcf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      | some p =>
        rw [hcf] at h; try dsimp only at h
        cases hgf : bundle.globals.find? (·.id == p.2.declId) with
        | none => rw [hgf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        | some g =>
          rw [hgf] at h; try dsimp only at h
          cases hgb : g.bytes with
          | none =>
            have hgn : g.bytes.isNone = true := by simp [hgb]
            simp only [hgn, ↓reduceIte] at h
            cases hgl : g.isLocal
            · cases hprop : g.isStdSizedTypeProp
              · simp only [hgl, hprop, Bool.false_or, Bool.not_false, ↓reduceIte] at h
                simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
              · simp only [hgl, hprop, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hev : evalSizedTypePropInt? T g.name implTys expectedTy with
                | none => rw [hev] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
                | some n =>
                  rw [hev] at h; dsimp only at h
                  cases hbool : (expectedTy == .Bool) with
                  | true =>
                    simp only [hbool, ↓reduceIte] at h
                    have h' := except_pure_ok_eq h; cases h'
                    have hexp : expectedTy = .Bool := beq_iff_eq.mp hbool
                    subst hexp
                    exact ConstInst.traitConstEvalBool trId cid n
                      ⟨implId, implTys, implConsts, implTrs, timpl, p, g, hrr, htimpl, hcf, hgf, hgb, hgl, hprop, hev⟩
                  | false =>
                    simp only [hbool, Bool.false_eq_true, ↓reduceIte] at h
                    have h' := except_pure_ok_eq h; cases h'
                    have hne : expectedTy ≠ .Bool := fun heq => by subst heq; simp at hbool
                    exact ConstInst.traitConstEvalNonBool trId cid expectedTy n hne
                      ⟨implId, implTys, implConsts, implTrs, timpl, p, g, hrr, htimpl, hcf, hgf, hgb, hgl, hprop, hev⟩
            · simp only [hgl, Bool.true_or, ↓reduceIte] at h
              simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
          | some bs =>
            have hgn : g.bytes.isNone = false := by simp [hgb]
            have hgs : g.bytes.isSome = true := by simp [hgb]
            simp only [hgn, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hmk : (expectedTy.metaKind != PointerMetaKind.None) = true
            · simp only [hmk, ↓reduceIte, bind, Except.bind, throw, MonadExcept.throw,
                throwThe, MonadExceptOf.throw] at h
              cases h
            · simp only [hmk, Bool.false_eq_true, ↓reduceIte] at h
              have h' := except_pure_ok_eq h; cases h'
              have hmkEq : expectedTy.metaKind = PointerMetaKind.None := by
                cases hmk' : expectedTy.metaKind <;> simp [hmk'] at hmk ⊢
              have hmem : p.2.declId ∈ (markGlobalUsed st p.2.declId).usedGlobals := by
                simp only [markGlobalUsed]; split
                · rename_i hc; exact List.contains_iff_mem.mp hc
                · exact List.mem_cons_self ..
              rcases hemb.used_globals_sub p.2.declId hmem with ⟨gName, hgTbl, hgEq⟩
              rw [hgEq] at hgTbl
              exact ConstInst.traitConstGlobal (prog := prog) trId cid expectedTy p.2.declId ⟨mkName p.2.declId⟩
                ⟨implId, implTys, implConsts, implTrs, timpl, p, g, hrr, htimpl, hcf, hgf, hgs, rfl⟩
                hmkEq hgTbl rfl
    | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h

mutual
  theorem lowerPlaceCore?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
      {tbl : MonoTables} {env : MonoEnv} {allowPo : Bool} {p : PolyPlaceExpr}
      {st st' : MonoState} {pe : PlaceExpr} {tree : PointeeOnlyTree}
      {localTrees : List (Nat × PointeeOnlyTree)}
      (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
      (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
      (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
      (h : lowerPlaceCore? T bundle env p st [] {} allowPo localTrees = .ok (pe, tree, st')) :
      PlaceInstCore T bundle prog tbl env allowPo p pe := by
    cases p with
    | Local id =>
      unfold lowerPlaceCore? at h; dsimp only at h
      have h' := except_pure_ok_eq h; cases h'
      exact PlaceInstCore.local id
    | Global declId tArgs cArgs =>
      unfold lowerPlaceCore? at h; try dsimp only at h
      cases hgf : bundle.globals.find? (·.id == declId) with
      | none => rw [hgf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      | some g =>
        rw [hgf] at h; try dsimp only at h
        by_cases htl : g.isThreadLocal = true
        · simp only [htl, ↓reduceIte, bind, Except.bind, throw, MonadExcept.throw,
            throwThe, MonadExceptOf.throw] at h
          cases h
        · simp only [htl, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨gRes, hgRes, h⟩ := except_bind_ok h
          have hgty : resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty =
              .ok gRes.ty := by
            simp [resolvePolyTy?, Functor.map, Except.map, hgRes]
          try dsimp only at h
          cases hmk : gRes.ty.metaKind
          · rw [hmk] at h; dsimp only at h
            have h' := except_pure_ok_eq h; cases h'
            have hmem : declId ∈ (markGlobalUsed st declId).usedGlobals := by
              simp only [markGlobalUsed]; split
              · rename_i hc; exact List.contains_iff_mem.mp hc
              · exact List.mem_cons_self ..
            rcases hemb.used_globals_sub declId hmem with ⟨gName, hgTbl, hgEq⟩
            rw [hgEq] at hgTbl
            exact PlaceInstCore.global declId tArgs cArgs g gRes.ty ⟨mkName declId⟩ hgf hgty hmk hgTbl rfl
          all_goals (
            rw [hmk] at h; try dsimp only at h
            cases hpm : g.ptrMetadata? with
            | none => rw [hpm] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
            | some pm =>
              rw [hpm] at h; try dsimp only at h
              obtain ⟨⟨metaVal, st1⟩, hpmL, h⟩ := except_bind_ok h
              have h' := except_pure_ok_eq h; cases h'
              have hfit1 : MonoIdsFit st1 :=
                MonoIdsFit.of_rawSub (markGlobalUsed_rawSub st1 declId) hfit
              rcases lowerConst?_sub_wf T bundle _ pm _ st st1 metaVal hwf hfit1
                  hOracle EnvNoCycleStubs.empty EnvDynKeysNorm.empty hpmL with ⟨_, hwf1⟩
              rcases markGlobalUsed_sub_wf st1 declId hwf1 with ⟨hs2, _⟩
              have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
              have hpmInst := lowerConst?_sound hwf hfit1 hemb1 hfns
                hOracle EnvNoCycleStubs.empty EnvDynKeysNorm.empty hProm hpmL
              have hmem : declId ∈ (markGlobalUsed st1 declId).usedGlobals := by
                simp only [markGlobalUsed]; split
                · rename_i hc; exact List.contains_iff_mem.mp hc
                · exact List.mem_cons_self ..
              rcases hemb.used_globals_sub declId hmem with ⟨gName, hgTbl, hgEq⟩
              rw [hgEq] at hgTbl
              have hne : gRes.ty.metaKind ≠ .None := by intro h0; rw [h0] at hmk; cases hmk
              have hinst := PlaceInstCore.globalWide (allowPo := allowPo) (env := env)
                declId tArgs cArgs g gRes.ty ⟨mkName declId⟩ pm metaVal
                hgf hgty hne hpm (by rw [hmk]; exact hpmInst) hgTbl rfl
              rw [hmk] at hinst
              exact hinst)
    | Deref operand pty =>
      unfold lowerPlaceCore? at h; try dsimp only at h
      obtain ⟨⟨opExpr, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨r, hr, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact PlaceInstCore.deref_ok_ty
        (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hr rfl
    | Field root field =>
      unfold lowerPlaceCore? at h; try dsimp only at h
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl, h⟩ := except_bind_ok h
      dsimp only at h
      split at h
      all_goals try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done)
      all_goals (
        dsimp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · have h' := except_pure_ok_eq h; cases h'
          exact PlaceInstCore.field root field mRoot
            (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl))
    | Index root index =>
      unfold lowerPlaceCore? at h; try dsimp only at h
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mIdx, st2⟩, hl2, h⟩ := except_bind_ok h
      cases rootTree
      all_goals (
        dsimp only at h
        split at h
        · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          cases h
        · have h' := except_pure_ok_eq h; cases h'
          have hfit1 : MonoIdsFit st1 :=
            MonoIdsFit.of_rawSub (lowerValue?_rawSub T bundle env index st1 st' mIdx [] {} localTrees hl2) hfit
          rcases lowerPlaceCore?_sub_wf T bundle env root st st1 mRoot _ [] {} allowPo localTrees
              hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
          rcases lowerValue?_sub_wf T bundle env index st1 st' mIdx [] {} localTrees
              hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, _⟩
          have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
          have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
          exact PlaceInstCore.index root index mRoot mIdx
            (lowerPlaceCore?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hl1)
            (lowerValue?_sound hwf1 hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm1 hl2))
    | Downcast root adtId variantIdx =>
      unfold lowerPlaceCore? at h; try dsimp only at h
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨disc, hdisc, h⟩ := except_bind_ok h
      dsimp only at h
      split at h
      · dsimp only [bind, Except.bind, pure, Except.pure] at h
        have h' := except_pure_ok_eq h; cases h'
        exact PlaceInstCore.downcast root adtId variantIdx mRoot disc
          (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hdisc
      · split at h <;> (
          dsimp only [bind, Except.bind, pure, Except.pure] at h
          have h' := except_pure_ok_eq h; cases h'
          exact PlaceInstCore.downcast root adtId variantIdx mRoot disc
            (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hdisc)
      · simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  termination_by structural p

  theorem lowerValueList?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
      {tbl : MonoTables} {env : MonoEnv} {vs : List PolyValueExpr}
      {st st' : MonoState} {mvs : List ValueExpr}
      {localTrees : List (Nat × PointeeOnlyTree)}
      (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
      (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
      (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
      (h : lowerValueList? T bundle env vs st [] {} localTrees = .ok (mvs, st')) :
      ValueListInst T bundle prog tbl env vs mvs := by
    cases vs with
    | nil =>
      unfold lowerValueList? at h
      have h' := except_pure_ok_eq h; cases h'
      exact ValueListInst.nil
    | cons v rest =>
      unfold lowerValueList? at h; try dsimp only at h
      obtain ⟨⟨mv, st1⟩, hv, h⟩ := except_bind_ok h
      obtain ⟨⟨mRest, st2⟩, hr, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hfit1 : MonoIdsFit st1 :=
        MonoIdsFit.of_rawSub (lowerValueList?_rawSub T bundle env rest st1 st2 mRest [] {} localTrees hr) hfit
      rcases lowerValue?_sub_wf T bundle env v st st1 mv [] {} localTrees
          hwf hfit1 hOracle hEnvCyc hEnvNorm hv with ⟨hs1, hwf1⟩
      rcases lowerValueList?_sub_wf T bundle env rest st1 st2 mRest [] {} localTrees
          hwf1 hfit hOracle hEnvCyc hEnvNorm hr with ⟨hs2, _⟩
      have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
      have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
      exact ValueListInst.cons v rest mv mRest
        (lowerValue?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hv)
        (lowerValueList?_sound hwf1 hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm1 hr)
  termination_by structural vs

  theorem lowerValue?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
      {tbl : MonoTables} {env : MonoEnv} {v : PolyValueExpr}
      {st st' : MonoState} {ve : ValueExpr}
      {localTrees : List (Nat × PointeeOnlyTree)}
      (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
      (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
      (hOracle : OracleNoCycleStubs bundle)
      (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
      (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
      (h : lowerValue? T bundle env v st [] {} localTrees = .ok (ve, st')) :
      ValueInst T bundle prog tbl env v ve := by
    cases v with
    | Constant c pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, hmTy, h1⟩ := except_bind_ok h
      clear h
      try dsimp only at h1
      cases mTy with
      | Enum variants dt d sz al =>
        cases c with
        | Int disc it =>
          dsimp only at h1
          cases hget : variants.get disc with
          | none => rw [hget] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
          | some var =>
            rw [hget] at h1
            have h' := except_pure_ok_eq h1; cases h'
            exact ValueInst.constantEnumInt disc it pty variants dt d sz al var hmTy hget
        | Var depth vid =>
          dsimp only at h1
          cases hdep : (depth != 0)
          · simp only [hdep, Bool.false_eq_true, ↓reduceIte] at h1
            have hdepth : depth = 0 := by
              cases depth with | zero => rfl | succ _ => simp at hdep
            subst hdepth
            cases hcarg : env.constArgs[vid]? with
            | none => rw [hcarg] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
            | some disc =>
              rw [hcarg] at h1; dsimp only at h1
              cases hget : variants.get disc with
              | none => rw [hget] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
              | some var =>
                rw [hget] at h1
                have h' := except_pure_ok_eq h1; cases h'
                exact ValueInst.constantEnumVar vid disc pty variants dt d sz al var hmTy hcarg hget
          · simp only [hdep, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
        | _ =>
          all_goals exact (ValueInst.constant _ pty _ ve hmTy
            (Or.inr (And.intro (fun _ _ heq => nomatch heq) (fun _ _ heq => nomatch heq)))
            (lowerConst?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm h1))
      | Tuple fs hl ut =>
        cases fs with
        | nil =>
          cases c with
          | Int val it =>
            have h' := except_pure_ok_eq h1; cases h'
            exact ValueInst.constantUnitInt val it pty hl ut hmTy
          | Var depth vid =>
            have h' := except_pure_ok_eq h1; cases h'
            exact ValueInst.constantUnitVar depth vid pty hl ut hmTy
          | _ =>
            all_goals exact (ValueInst.constant _ pty _ ve hmTy
              (Or.inr (And.intro (fun _ _ heq => nomatch heq) (fun _ _ heq => nomatch heq)))
              (lowerConst?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm h1))
        | cons _ _ =>
          exact ValueInst.constant c pty _ ve hmTy
            (Or.inl (And.intro (fun _ _ _ _ _ heq => nomatch heq) (fun _ _ heq => nomatch heq)))
            (lowerConst?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm h1)
      | _ =>
        all_goals exact (ValueInst.constant c pty _ ve hmTy
          (Or.inl (And.intro (fun _ _ _ _ _ heq => nomatch heq) (fun _ _ heq => nomatch heq)))
          (lowerConst?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm h1))
    | Tuple elems pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, hmTy, h⟩ := except_bind_ok h
      obtain ⟨⟨mElems, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact ValueInst.tuple elems pty mElems mTy hmTy
        (lowerValueList?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
    | Repeat val count pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, hmTy, h⟩ := except_bind_ok h
      obtain ⟨n, hn, h⟩ := except_bind_ok h
      try dsimp only at h
      split at h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · rename_i hneg
        have hge : 0 ≤ n := by omega
        obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        exact ValueInst.repeat val count pty mVal n mTy hmTy hn hge
          (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
    | Union field expr unionTy =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mTy, hmTy, h⟩ := except_bind_ok h
      obtain ⟨⟨mExpr, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact ValueInst.union field expr unionTy mExpr mTy hmTy
        (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
    | Variant adtId variantIdx data enumTy =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨mEnumTy, hmEnumTy, h1⟩ := except_bind_ok h
      obtain ⟨disc, hdisc, h2⟩ := except_bind_ok h1
      clear h h1
      try dsimp only at h2
      cases mEnumTy with
      | Enum variants dt d sz al =>
        try dsimp only at h2
        cases hget : variants.get disc with
        | none =>
          rw [hget] at h2
          obtain ⟨_, hth, _⟩ := except_bind_ok h2
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth
        | some var =>
          rw [hget] at h2; try dsimp only at h2
          obtain ⟨variantTy, hvty, h3⟩ := except_bind_ok h2
          have hvty' := except_pure_ok_eq hvty
          subst hvty'
          try dsimp only at h3
          cases data with
          | Tuple elems pty =>
            obtain ⟨⟨mElems, st1⟩, hl, h4⟩ := except_bind_ok h3
            have h' := except_pure_ok_eq h4; cases h'
            exact ValueInst.variantTuple adtId variantIdx elems enumTy pty
              (.Enum variants dt d sz al) var.ty disc mElems hmEnumTy hdisc
              ⟨variants, dt, d, sz, al, var, rfl, hget, rfl⟩
              (lowerValueList?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
          | _ =>
            all_goals (
              obtain ⟨⟨mData, st1⟩, hl, h4⟩ := except_bind_ok h3
              have h' := except_pure_ok_eq h4; cases h'
              exact ValueInst.variantOther adtId variantIdx _ enumTy
                (.Enum variants dt d sz al) disc mData
                (fun _ _ heq => by cases heq) hmEnumTy hdisc
                ⟨variants, dt, d, sz, al, var, rfl, hget⟩
                (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl))
      | _ =>
        all_goals (
          obtain ⟨_, hth, _⟩ := except_bind_ok h2
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hth; cases hth)
    | GetDiscriminant place placeTy? =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mPlace, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      cases placeTy? with
      | none =>
        dsimp only at h
        obtain ⟨isEnum, his, h⟩ := except_bind_ok h
        have his' := except_pure_ok_eq his; subst his'
        simp only [↓reduceIte] at h
        have h' := except_pure_ok_eq h; cases h'
        exact ValueInst.getDiscriminant place none mPlace
          (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) (Or.inl rfl)
      | some ptId =>
        dsimp only at h
        obtain ⟨mPt, hmPt, h⟩ := except_bind_ok h
        obtain ⟨isEnum, his, h⟩ := except_bind_ok h
        have his' := except_pure_ok_eq his; subst his'
        cases mPt with
        | Enum variants dt d sz al =>
          simp only [↓reduceIte] at h
          have h' := except_pure_ok_eq h; cases h'
          exact ValueInst.getDiscriminant place (some ptId) mPlace
            (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
            (Or.inr ⟨ptId, variants, dt, d, sz, al, rfl, hmPt⟩)
        | _ =>
          all_goals (
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have h' := except_pure_ok_eq h; cases h'
            exact ValueInst.getDiscriminantNonEnum place ptId _ mPlace
              (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hmPt
              (fun _ _ _ _ _ heq => by cases heq))
    | Load place =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mPlace, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact ValueInst.load place mPlace
        (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
    | AddrOf target ptrTy =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mTarget, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨mPtrTy, hmPtrTy, h⟩ := except_bind_ok h
      try dsimp only at h
      cases mPtrTy
      case Ptr pt =>
        have hEmpty : ({} : Std.HashSet Nat).isEmpty = true := rfl
        simp only [hEmpty, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        have h' := except_pure_ok_eq h; cases h'
        exact ValueInst.addrOf target ptrTy mTarget pt
          (lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hmPtrTy
      all_goals (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
    | UnOp op operand =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mOperand, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨res, hres, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact ValueInst.unOp op operand mOperand ve
        (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hres
    | BinOp op left right =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨⟨mLeft, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mRight, st2⟩, hl2, h⟩ := except_bind_ok h
      obtain ⟨res, hres, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hfit1 : MonoIdsFit st1 :=
        MonoIdsFit.of_rawSub (lowerValue?_rawSub T bundle env right st1 st2 mRight [] {} localTrees hl2) hfit
      rcases lowerValue?_sub_wf T bundle env left st st1 mLeft [] {} localTrees
          hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
      rcases lowerValue?_sub_wf T bundle env right st1 st2 mRight [] {} localTrees
          hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, _⟩
      have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
      have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
      exact ValueInst.binOp op left right mLeft mRight ve
        (lowerValue?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hl1)
        (lowerValue?_sound hwf1 hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm1 hl2) hres
    | SizeOf pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨sz, hsz, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact ValueInst.sizeOf pty sz hsz
    | AlignOf pty =>
      unfold lowerValue? at h; try dsimp only at h
      obtain ⟨al, hal, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      exact ValueInst.alignOf pty al hal
  termination_by structural v
end

theorem lowerPlace?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {p : PolyPlaceExpr}
    {st st' : MonoState} {pe : PlaceExpr}
    {localTrees : List (Nat × PointeeOnlyTree)}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : lowerPlace? T bundle env p st [] {} localTrees = .ok (pe, st')) :
    PlaceInst T bundle prog tbl env p pe := by
  unfold lowerPlace? at h; try dsimp only at h
  obtain ⟨⟨mp, tree, st1⟩, hl, h⟩ := except_bind_ok h
  have h' := except_pure_ok_eq h; cases h'
  exact lowerPlaceCore?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl

theorem lowerStmt?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {stmt : PolyStatement}
    {st st' : MonoState} {ms : Statement}
    {localTrees : List (Nat × PointeeOnlyTree)}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : lowerStmt? T bundle env stmt st [] {} localTrees = .ok (ms, st')) :
    StmtInst T bundle prog tbl env stmt ms := by
  cases stmt with
  | Assign dest src =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mDest, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mSrc, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hfit1 : MonoIdsFit st1 :=
      MonoIdsFit.of_rawSub (lowerValue?_rawSub T bundle env src st1 st2 mSrc [] {} localTrees hl2) hfit
    rcases lowerPlace?_sub_wf T bundle env dest st st1 mDest [] {} localTrees
        hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
    rcases lowerValue?_sub_wf T bundle env src st1 st2 mSrc [] {} localTrees
        hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, _⟩
    have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
    have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
    exact StmtInst.assign dest src mDest mSrc
      (lowerPlace?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hl1)
      (lowerValue?_sound hwf1 hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm1 hl2)
  | PlaceMention p =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mP, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact StmtInst.placeMention p mP
      (lowerPlace?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
  | SetDiscriminant dest adtId variantIdx =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mDest, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨disc, hdisc, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact StmtInst.setDiscriminant dest adtId variantIdx mDest disc
      (lowerPlace?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hdisc
  | Validate p fnEntry =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mP, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact StmtInst.validate p fnEntry mP
      (lowerPlace?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
  | Deinit p =>
    unfold lowerStmt? at h; try dsimp only at h
    obtain ⟨⟨mP, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact StmtInst.deinit p mP
      (lowerPlace?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
  | StorageLive loc =>
    unfold lowerStmt? at h; cases h; exact StmtInst.storageLive loc
  | StorageDead loc =>
    unfold lowerStmt? at h; cases h; exact StmtInst.storageDead loc

theorem lowerArg?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {arg : PolyArgumentExpr}
    {st st' : MonoState} {ma : ArgumentExpr}
    {localTrees : List (Nat × PointeeOnlyTree)}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : lowerArg? T bundle env arg st [] {} localTrees = .ok (ma, st')) :
    ArgInst T bundle prog tbl env arg ma := by
  cases arg with
  | ByValue v =>
    unfold lowerArg? at h; try dsimp only at h
    obtain ⟨⟨mv, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ArgInst.byValue v mv
      (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
  | InPlace p =>
    unfold lowerArg? at h; try dsimp only at h
    obtain ⟨⟨mp, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact ArgInst.inPlace p mp
      (lowerPlace?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)

private theorem lowerArgs_loop_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} (args : List PolyArgumentExpr)
    (st stMid : MonoState) (acc mArgs : List ArgumentExpr)
    (localTrees : List (Nat × PointeeOnlyTree))
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit stMid)
    (hemb : MonoTables.Embedded stMid prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (hfor : ForIn.forIn args (st, acc) (fun a b => do
      let (ma, st') ← lowerArg? T bundle env a b.1 [] {} localTrees
      pure (ForInStep.yield (st', b.2 ++ [ma]))) = .ok (stMid, mArgs)) :
    ∃ suffix, mArgs = acc ++ suffix ∧ ListRel (ArgInst T bundle prog tbl env) args suffix := by
  induction args generalizing st stMid acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
    rcases hfor with ⟨rfl, rfl⟩
    exact ⟨[], by simp, ListRel.nil⟩
  | cons a rest ih =>
    rw [List.forIn_cons] at hfor
    obtain ⟨step, hstep, hrest⟩ := except_bind_ok hfor
    obtain ⟨⟨ma, st1⟩, ha, hs⟩ := except_bind_ok hstep
    have hs' := except_pure_ok_eq hs; cases hs'
    have hrestRaw : MonoState.RawSub st1 stMid := by
      refine list_forIn_except_rel rest (st1, acc ++ [ma]) (stMid, mArgs) _
        (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
        (fun b => MonoState.RawSub.refl b.1)
        (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
        (fun x _ b _ hs0 => by
          obtain ⟨⟨mx, nx⟩, hx, hs0'⟩ := except_bind_ok hs0
          have hs0'' := except_pure_ok_eq hs0'; cases hs0''
          exact lowerArg?_rawSub T bundle env x b.1 nx mx [] {} localTrees hx)
        hrest
    have hfit1 : MonoIdsFit st1 := MonoIdsFit.of_rawSub hrestRaw hfit
    rcases lowerArg?_sub_wf T bundle env a st st1 ma [] {} localTrees
        hwf hfit1 hOracle hEnvCyc hEnvNorm ha with ⟨hs1, hwf1⟩
    have hrestSub : MonoState.Sub st1 stMid := by
      refine (list_forIn_except_inv_fit rest (st1, acc ++ [ma]) (stMid, mArgs) _
        (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
        (fun b => MonoState.RawSub.refl b.1)
        (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
        (fun b => MonoIdsFit b.1)
        (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
        (fun b => MonoState.Sub st1 b.1 ∧ MonoState.Wf T bundle b.1)
        ⟨MonoState.Sub.refl st1, hwf1⟩
        (fun x _ b _ hs0 => by
          obtain ⟨⟨mx, nx⟩, hx, hs0'⟩ := except_bind_ok hs0
          have hs0'' := except_pure_ok_eq hs0'; cases hs0''
          exact lowerArg?_rawSub T bundle env x b.1 nx mx [] {} localTrees hx)
        (fun x _ b ⟨hsb, hwfb⟩ _ hs0 => by
          obtain ⟨⟨mx, nx⟩, hx, hs0'⟩ := except_bind_ok hs0
          have hs0'' := except_pure_ok_eq hs0'; cases hs0''
          intro hfb
          rcases lowerArg?_sub_wf T bundle env x b.1 nx mx [] {} localTrees
              hwfb hfb hOracle hEnvCyc hEnvNorm hx with ⟨h1, h2⟩
          exact ⟨MonoState.Sub.trans hsb h1, h2⟩)
        hfit hrest).1
    have hemb1 := MonoTables.Embedded.of_sub hrestSub hemb
    have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
    have hinstA := lowerArg?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm ha
    rcases ih st1 stMid (acc ++ [ma]) hwf1 hfit hemb hProm1 hrest with ⟨suf, hmEq, hrel⟩
    exact ⟨ma :: suf, by rw [hmEq, List.append_assoc, List.singleton_append], ListRel.cons hinstA hrel⟩

theorem lowerArgsAndRet?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {args : List PolyArgumentExpr} {ret : PolyPlaceExpr}
    {st st' : MonoState} {mArgs : List ArgumentExpr} {mRet : PlaceExpr}
    {localTrees : List (Nat × PointeeOnlyTree)}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : lowerArgsAndRet? T bundle env args ret st [] {} localTrees = .ok (mArgs, mRet, st')) :
    ListRel (ArgInst T bundle prog tbl env) args mArgs ∧ PlaceInst T bundle prog tbl env ret mRet := by
  unfold lowerArgsAndRet? at h; try dsimp only at h
  obtain ⟨⟨stMid, mArgs'⟩, hforIn, h⟩ := except_bind_ok h
  obtain ⟨⟨mRet', st2⟩, hp, hret⟩ := except_bind_ok h
  have hret' := except_pure_ok_eq hret; cases hret'
  have hfitMid : MonoIdsFit stMid :=
    MonoIdsFit.of_rawSub (lowerPlace?_rawSub T bundle env ret stMid st2 mRet' [] {} localTrees hp) hfit
  have hsubMid : MonoState.Sub st stMid ∧ MonoState.Wf T bundle stMid := by
    refine list_forIn_except_inv_fit args (st, []) (stMid, mArgs') _
      (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
      (fun b => MonoState.RawSub.refl b.1)
      (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
      (fun b => MonoIdsFit b.1)
      (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
      (fun b => MonoState.Sub st b.1 ∧ MonoState.Wf T bundle b.1)
      ⟨MonoState.Sub.refl st, hwf⟩
      (fun a _ b _ hs0 => by
        obtain ⟨⟨ma, nx⟩, hx, hs0'⟩ := except_bind_ok hs0
        have hs0'' := except_pure_ok_eq hs0'; cases hs0''
        exact lowerArg?_rawSub T bundle env a b.1 nx ma [] {} localTrees hx)
      (fun a _ b ⟨hsb, hwfb⟩ _ hs0 => by
        obtain ⟨⟨ma, nx⟩, hx, hs0'⟩ := except_bind_ok hs0
        have hs0'' := except_pure_ok_eq hs0'; cases hs0''
        intro hfb
        rcases lowerArg?_sub_wf T bundle env a b.1 nx ma [] {} localTrees
            hwfb hfb hOracle hEnvCyc hEnvNorm hx with ⟨h1, h2⟩
        exact ⟨MonoState.Sub.trans hsb h1, h2⟩)
      hfitMid hforIn
  rcases lowerPlace?_sub_wf T bundle env ret stMid st2 mRet' [] {} localTrees
      hsubMid.2 hfit hOracle hEnvCyc hEnvNorm hp with ⟨hs2, _⟩
  have hembMid := MonoTables.Embedded.of_sub hs2 hemb
  have hPromMid := promGlobalsBounded_mono hProm hsubMid.1.toRawSub
  rcases lowerArgs_loop_sound args st stMid [] mArgs' localTrees
      hwf hfitMid hembMid hfns hOracle hEnvCyc hEnvNorm hProm hforIn
    with ⟨suf, hmeq, hrel⟩
  simp only [List.nil_append] at hmeq
  subst hmeq
  exact ⟨hrel, lowerPlace?_sound hsubMid.2 hfit hemb hfns hOracle hEnvCyc hEnvNorm hPromMid hp⟩

theorem lowerResolvedCall?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee} {resolvedCallee : ResolvedCallee}
    {cc : CallingConvention} {args : List PolyArgumentExpr} {ret : PolyPlaceExpr}
    {mArgs0 : List ArgumentExpr} {mRet : PlaceExpr}
    {nextOpt unwindOpt : Option Nat} {st st' : MonoState} {mt : Terminator}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (hrc : resolveCalleeFull? T bundle env callee = .ok resolvedCallee)
    (hargs : ListRel (ArgInst T bundle prog tbl env) args mArgs0)
    (hret : PlaceInst T bundle prog tbl env ret mRet)
    (h : lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet
      (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩))
      st false [] [] none = .ok (mt, st')) :
    TermInst T bundle prog tbl env (.Call callee cc args ret nextOpt unwindOpt) mt := by
  cases resolvedCallee with
  | noopDestruct =>
    unfold lowerResolvedCall? at h; dsimp only at h
    have hc := CalleeInst.noopDestruct (prog := prog) (tbl := tbl) callee hrc
    cases nextOpt with
    | none =>
      simp only [Option.map, pure, Except.pure] at h; cases h
      exact TermInst.callNoopDestruct callee cc args ret none unwindOpt .Unreachable hc rfl
    | some nb =>
      simp only [Option.map, pure, Except.pure] at h; cases h
      exact TermInst.callNoopDestruct callee cc args ret (some nb) unwindOpt (.Goto ⟨mkName nb⟩) hc rfl
  | mono key =>
    unfold lowerResolvedCall? at h
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
    cases h
    have ⟨hKeyCyc, hKeyNorm⟩ :=
      resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle env hEnvCyc hEnvNorm callee key hrc
    have hcal := resolveCalleeFull?_sound_mono hwf hfit hemb hfns hKeyCyc hKeyNorm hrc rfl
    exact TermInst.call callee cc args ret nextOpt unwindOpt _ mArgs0 mRet hcal hargs hret
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    unfold lowerResolvedCall? at h; try dsimp only at h
    obtain ⟨⟨calleeName, byValRawRecvTy?, st1⟩, hd, h⟩ := except_bind_ok h
    cases byValRawRecvTy? with
    | none =>
      dsimp only at h
      obtain ⟨mArgs, hm, h⟩ := except_bind_ok h
      have hm' := except_pure_ok_eq hm; subst hm'
      have h' := except_pure_ok_eq h; cases h'
      have hcal := resolveCalleeFull?_sound_dyn hwf hfit hemb hrc hd
      exact TermInst.call callee cc args ret nextOpt unwindOpt calleeName mArgs0 mRet hcal hargs hret
    | some rawRecvTy =>
      cases mArgs0 with
      | nil =>
        simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        cases h
      | cons a rest =>
        cases a with
        | ByValue _ =>
          simp only [bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          cases h
        | InPlace recvPlace =>
          dsimp only at h
          obtain ⟨mArgs, hm, h⟩ := except_bind_ok h
          have hm' := except_pure_ok_eq hm; subst hm'
          have h' := except_pure_ok_eq h; cases h'
          rcases internDynDispatchTrampoline?_sub_wf T bundle tid dynTys dynConsts methodId
              mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
              dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
              st st' calleeName (some rawRecvTy) hwf hfit hd
            with ⟨_, _, ⟨fn, hfnSt⟩⟩
          have hfnProg : prog.functions.get calleeName = some fn := hemb.funs_sub calleeName fn hfnSt
          exact TermInst.callDynByVal callee cc args ret nextOpt unwindOpt tid dynTys dynConsts
            methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
            dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
            calleeName rawRecvTy fn recvPlace rest mRet hrc
            ⟨st, st', hwf.dynTramp_nodup, hd, hemb⟩ hfnProg hargs hret
  | builtinCopyClone isCloneFrom rSelf =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h
    have htbl := internBuiltinCopyClone?_tbl isCloneFrom rSelf st hwf hfit hemb
    obtain ⟨fn, hfnSt⟩ := internBuiltinCopyClone?_fn_defined isCloneFrom rSelf st hwf
    have hfnProg : prog.functions.get (internBuiltinCopyClone? isCloneFrom rSelf st).1 = some fn :=
      hemb.funs_sub _ fn hfnSt
    have hcal : CalleeInst T bundle prog tbl env callee
        (some (internBuiltinCopyClone? isCloneFrom rSelf st).1) :=
      CalleeInst.builtinCopyClone callee isCloneFrom rSelf _ fn hrc htbl
        ⟨st, (internBuiltinCopyClone? isCloneFrom rSelf st).2, hwf.builtinCopyClones_beq_pw, rfl, hemb⟩ hfnProg
    exact TermInst.call callee cc args ret nextOpt unwindOpt _ mArgs0 mRet hcal hargs hret
  | staticGlobalGetter gid gTy =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h
    have hcal := resolveCalleeFull?_sound_static hwf hfit hemb hrc rfl
    exact TermInst.call callee cc args ret nextOpt unwindOpt _ mArgs0 mRet hcal hargs hret
  | staticInitAddr gid =>
    unfold lowerResolvedCall? at h; try dsimp only at h
    obtain ⟨⟨calleeName, st1⟩, hi, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hcal := resolveCalleeFull?_sound_staticInitAddr hwf hfit hemb hOracle hProm hrc hi
    exact TermInst.call callee cc args ret nextOpt unwindOpt calleeName mArgs0 mRet hcal hargs hret

theorem lowerTerm?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {term : PolyTerminator}
    {st st' : MonoState} {mt : Terminator}
    {localTrees : List (Nat × PointeeOnlyTree)}
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : lowerTerm? T bundle env term st [] false {} [] none localTrees = .ok (mt, st')) :
    TermInst T bundle prog tbl env term mt := by
  cases term with
  | Goto bid =>
    unfold lowerTerm? at h; cases h; exact TermInst.goto bid
  | Switch val casesList fb =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨cmap, hfor, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hcmap := list_forIn_foldl_except casesList SpecMap.empty cmap
      (fun m p => (m.insert p.1 ⟨mkName p.2⟩).2) hfor
    exact TermInst.switch val casesList fb mVal cmap
      (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl) hcmap
  | Unreachable =>
    unfold lowerTerm? at h; cases h; exact TermInst.unreachable
  | Intrinsic intr args ret nextOpt =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mArgs, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hfit1 : MonoIdsFit st1 :=
      MonoIdsFit.of_rawSub (lowerPlace?_rawSub T bundle env ret st1 st2 mRet [] {} localTrees hl2) hfit
    rcases lowerValueList?_sub_wf T bundle env args st st1 mArgs [] {} localTrees
        hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
    rcases lowerPlace?_sub_wf T bundle env ret st1 st2 mRet [] {} localTrees
        hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, _⟩
    have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
    have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
    exact TermInst.intrinsic intr args ret nextOpt mArgs mRet
      (valueListInst_iff_listRel.mp (lowerValueList?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hl1))
      (lowerPlace?_sound hwf1 hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm1 hl2)
  | Call callee cc args ret nextOpt unwindOpt =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨rc, hrc, h⟩ := except_bind_ok h
    try dsimp only at h
    split at h
    · have hc := CalleeInst.noopDestruct (prog := prog) (tbl := tbl) callee hrc
      cases nextOpt with
      | none =>
        have h' := except_pure_ok_eq h; cases h'
        exact TermInst.callNoopDestruct callee cc args ret none unwindOpt .Unreachable hc rfl
      | some nb =>
        have h' := except_pure_ok_eq h; cases h'
        exact TermInst.callNoopDestruct callee cc args ret (some nb) unwindOpt (.Goto ⟨mkName nb⟩) hc rfl
    · obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
      have hfit1 : MonoIdsFit st1 :=
        MonoIdsFit.of_rawSub (lowerResolvedCall?_rawSub T bundle rc cc mArgs0 mRet _ _ st1 st' mt false _ [] none h) hfit
      rcases lowerArgsAndRet?_sub_wf T bundle env args ret st st1 mArgs0 mRet [] {} localTrees
          hwf hfit1 hOracle hEnvCyc hEnvNorm hl with ⟨hs1, hwf1⟩
      have hRcCyc : ∀ key, rc = .mono key → EnvNoCycleStubs key.env := fun key heq =>
        (resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle env hEnvCyc hEnvNorm callee key (heq ▸ hrc)).1
      have hRcNorm : ∀ key, rc = .mono key → EnvDynKeysNorm key.env := fun key heq =>
        (resolveCalleeFull?_mono_noCycleStubs_norm T bundle hOracle env hEnvCyc hEnvNorm callee key (heq ▸ hrc)).2
      rcases lowerResolvedCall?_sub_wf T bundle rc cc mArgs0 mRet _ _ st1 st' mt false _ [] none
          hwf1 hfit hOracle hRcCyc hRcNorm h with ⟨hs2, _⟩
      have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
      have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
      obtain ⟨hargs, hret⟩ := lowerArgsAndRet?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hl
      exact lowerResolvedCall?_sound hwf1 hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm1 hrc hargs hret h
  | Drop _ _ _ _ _ _ _ _ =>
    unfold lowerTerm? at h; cases h
  | CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mFnVal, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mArgs, mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hfit1 : MonoIdsFit st1 :=
      MonoIdsFit.of_rawSub (lowerArgsAndRet?_rawSub T bundle env args ret st1 st2 mArgs mRet [] {} localTrees hl2) hfit
    rcases lowerValue?_sub_wf T bundle env fnVal st st1 mFnVal [] {} localTrees
        hwf hfit1 hOracle hEnvCyc hEnvNorm hl1 with ⟨hs1, hwf1⟩
    rcases lowerArgsAndRet?_sub_wf T bundle env args ret st1 st2 mArgs mRet [] {} localTrees
        hwf1 hfit hOracle hEnvCyc hEnvNorm hl2 with ⟨hs2, _⟩
    have hemb1 := MonoTables.Embedded.of_sub hs2 hemb
    have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
    have hfInst := lowerValue?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hl1
    obtain ⟨hargs, hret⟩ := lowerArgsAndRet?_sound hwf1 hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm1 hl2
    exact TermInst.callIndirect fnVal cc args ret nextOpt unwindOpt mFnVal mArgs mRet hfInst hargs hret
  | Return =>
    unfold lowerTerm? at h; cases h; exact TermInst.return
  | StartUnwind payload ub =>
    unfold lowerTerm? at h; try dsimp only at h
    obtain ⟨⟨mPay, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    exact TermInst.startUnwind payload ub mPay
      (lowerValue?_sound hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm hl)
  | StopUnwind nb =>
    unfold lowerTerm? at h; cases h; exact TermInst.stopUnwind nb
  | ResumeUnwind =>
    unfold lowerTerm? at h; cases h; exact TermInst.resumeUnwind

private theorem PolyStatement.isPureStandard_noTypedGetDisc {s : PolyStatement}
    (h : s.isPureStandard = true) : s.noTypedGetDisc = true := by
  cases s with
  | Validate p fnEntry =>
    cases fnEntry
    · cases p with
      | Local _ => simp [PolyStatement.isPureStandard] at h
      | _ => simpa [PolyStatement.isPureStandard, PolyStatement.noTypedGetDisc] using h
    · simpa [PolyStatement.isPureStandard, PolyStatement.noTypedGetDisc] using h
  | _ => exact h

private theorem PolyTerminator.isPureStandard_noTypedGetDisc {t : PolyTerminator}
    (h : t.isPureStandard = true) : t.noTypedGetDisc = true := by
  cases t with
  | Goto _ | Unreachable | Return | StopUnwind _ | ResumeUnwind
  | Switch _ _ _ | StartUnwind _ _ | Intrinsic _ _ _ _ | CallIndirect _ _ _ _ _ _ => exact h
  | Call callee _ _ _ _ _ =>
    cases callee with
    | Trait _ _ _ _ _ _ => simp [PolyTerminator.isPureStandard] at h
    | _ => exact h
  | Drop _ _ _ _ _ _ _ _ => simp [PolyTerminator.isPureStandard] at h

private theorem pure_assign_match_elim {α : Type} {s : PolyStatement}
    (hs : s.isPureStandard = true)
    (kBad : PolyPlaceExpr → PolyTyId → Except String α)
    (kGood : Except String α) :
    (match s with
    | .Assign dest (.GetDiscriminant _ (some ptId)) => kBad dest ptId
    | _ => kGood) = kGood := by
  cases s with
  | Assign dest src =>
    cases src with
    | GetDiscriminant _ pty? =>
      cases pty? with
      | some _ =>
        dsimp only [PolyStatement.isPureStandard, PolyValueExpr.noTypedGetDisc] at hs
        simp at hs
      | none => rfl
    | _ => rfl
  | _ => rfl

private theorem mutual_noDisc_aux
    (fp : PolyPlaceExpr → Except String (List PolyPlaceExpr))
    (fvl : List PolyValueExpr → Except String (List PolyPlaceExpr))
    (fv : PolyValueExpr → Except String (List PolyPlaceExpr))
    (hfp : ∀ p, fp p = match p with
      | .Local _ | .Global _ _ _ => pure []
      | .Deref operand _ => fv operand
      | .Field root _ | .Downcast root _ _ => fp root
      | .Index root index => do
        let ps1 ← fp root
        let ps2 ← fv index
        pure (ps1 ++ ps2))
    (hfvl : ∀ vs, fvl vs = match vs with
      | [] => pure []
      | v :: rest => do
        let ps1 ← fv v
        let ps2 ← fvl rest
        pure (ps1 ++ ps2))
    (hfv : ∀ v, v.noTypedGetDisc = true → fv v = match v with
      | .Constant _ _ | .SizeOf _ | .AlignOf _ => pure []
      | .Tuple elems _ => fvl elems
      | .Repeat val _ _ | .Union _ val _ | .Variant _ _ val _ | .UnOp _ val => fv val
      | .GetDiscriminant place none => Except.bind (fp place) pure
      | .Load place | .AddrOf place _ => fp place
      | .GetDiscriminant _ (some _) => pure []
      | .BinOp _ l r => do
        let ps1 ← fv l
        let ps2 ← fv r
        pure (ps1 ++ ps2)) :
    (∀ p : PolyPlaceExpr, p.noTypedGetDisc = true → fp p = .ok []) ∧
    (∀ vs : List PolyValueExpr, PolyValueExpr.listNoTypedGetDisc vs = true → fvl vs = .ok []) ∧
    (∀ v : PolyValueExpr, v.noTypedGetDisc = true → fv v = .ok []) := by
  have hBound : ∀ (n : Nat),
      (∀ p : PolyPlaceExpr, sizeOf p ≤ n → p.noTypedGetDisc = true → fp p = .ok []) ∧
      (∀ vs : List PolyValueExpr, sizeOf vs ≤ n → PolyValueExpr.listNoTypedGetDisc vs = true → fvl vs = .ok []) ∧
      (∀ v : PolyValueExpr, sizeOf v ≤ n → v.noTypedGetDisc = true → fv v = .ok []) := by
    intro n
    refine Nat.strongRecOn n fun n ih => by
      have hp_fn : ∀ p : PolyPlaceExpr, sizeOf p ≤ n → p.noTypedGetDisc = true → fp p = .ok [] := by
        intro p hsz hp
        rw [hfp p]
        cases p with
        | Local _ | Global _ _ _ => rfl
        | Deref op ty =>
          dsimp only
          have hlt : sizeOf op < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          exact (ih (sizeOf op) hlt).2.2 op (Nat.le_refl _) hp
        | Field root _ | Downcast root _ _ =>
          dsimp only
          have hlt : sizeOf root < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          exact (ih (sizeOf root) hlt).1 root (Nat.le_refl _) hp
        | Index root idx =>
          dsimp only
          simp only [PolyPlaceExpr.noTypedGetDisc, Bool.and_eq_true] at hp
          have hlt1 : sizeOf root < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          have hlt2 : sizeOf idx < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          rw [(ih (sizeOf root) hlt1).1 root (Nat.le_refl _) hp.1,
              (ih (sizeOf idx) hlt2).2.2 idx (Nat.le_refl _) hp.2]
          rfl
      have hvl_fn : ∀ vs : List PolyValueExpr, sizeOf vs ≤ n →
          PolyValueExpr.listNoTypedGetDisc vs = true → fvl vs = .ok [] := by
        intro vs hsz hvs
        rw [hfvl vs]
        cases vs with
        | nil => rfl
        | cons v rest =>
          dsimp only
          simp only [PolyValueExpr.listNoTypedGetDisc, Bool.and_eq_true] at hvs
          have hlt1 : sizeOf v < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          have hlt2 : sizeOf rest < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          rw [(ih (sizeOf v) hlt1).2.2 v (Nat.le_refl _) hvs.1,
              (ih (sizeOf rest) hlt2).2.1 rest (Nat.le_refl _) hvs.2]
          rfl
      have hv_fn : ∀ v : PolyValueExpr, sizeOf v ≤ n → v.noTypedGetDisc = true → fv v = .ok [] := by
        intro v hsz hv
        rw [hfv v hv]
        cases v with
        | Constant _ _ | SizeOf _ | AlignOf _ => rfl
        | Tuple elems _ =>
          dsimp only
          dsimp only [PolyValueExpr.noTypedGetDisc] at hv
          have hlt : sizeOf elems < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          exact (ih (sizeOf elems) hlt).2.1 elems (Nat.le_refl _) hv
        | Repeat val _ _ | Union _ val _ | Variant _ _ val _ | UnOp _ val =>
          dsimp only
          have hlt : sizeOf val < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          exact (ih (sizeOf val) hlt).2.2 val (Nat.le_refl _) hv
        | GetDiscriminant place pty? =>
          cases pty? with
          | some _ => contradiction
          | none =>
            dsimp only
            have hlt : sizeOf place < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
            rw [(ih (sizeOf place) hlt).1 place (Nat.le_refl _) hv]
            rfl
        | Load place | AddrOf place _ =>
          dsimp only
          have hlt : sizeOf place < n := Nat.lt_of_lt_of_le (by simp; try omega) hsz
          exact (ih (sizeOf place) hlt).1 place (Nat.le_refl _) hv
        | BinOp _ l r =>
          dsimp only
          simp only [PolyValueExpr.noTypedGetDisc, Bool.and_eq_true] at hv
          have hlt1 : sizeOf l < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          have hlt2 : sizeOf r < n := Nat.lt_of_lt_of_le (by simp; omega) hsz
          rw [(ih (sizeOf l) hlt1).2.2 l (Nat.le_refl _) hv.1,
              (ih (sizeOf r) hlt2).2.2 r (Nat.le_refl _) hv.2]
          rfl
      exact ⟨hp_fn, hvl_fn, hv_fn⟩
  exact ⟨fun p hp => (hBound (sizeOf p)).1 p (Nat.le_refl _) hp,
         fun vs hvs => (hBound (sizeOf vs)).2.1 vs (Nat.le_refl _) hvs,
         fun v hv => (hBound (sizeOf v)).2.2 v (Nat.le_refl _) hv⟩

private theorem except_ite_true_elim {α : Type} {c : Bool}
    {t e : Except String α} {r : α}
    (hc : c = true) (h : (if c then t else e) = .ok r) : t = .ok r := by
  rw [hc] at h; exact h

private theorem mutual_noDisc_stmt_ok_nil
    {colStmt : PolyStatement → Except String (List PolyPlaceExpr)}
    {fp : PolyPlaceExpr → Except String (List PolyPlaceExpr)}
    {fvl : List PolyValueExpr → Except String (List PolyPlaceExpr)}
    {fv : PolyValueExpr → Except String (List PolyPlaceExpr)}
    {s0 : PolyStatement} {dps : List PolyPlaceExpr}
    (hobs : colStmt s0 = .ok dps)
    (hs0 : s0.noTypedGetDisc = true)
    (hcol : ∀ s, colStmt s = match s with
      | .Assign d src => do let ps1 ← fp d; let ps2 ← fv src; pure (ps1 ++ ps2)
      | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p => fp p
      | .StorageLive _ | .StorageDead _ => pure [])
    (hfv : ∀ v, v.noTypedGetDisc = true → fv v = match v with
      | .Constant _ _ | .SizeOf _ | .AlignOf _ => pure []
      | .Tuple elems _ => fvl elems
      | .Repeat val _ _ | .Union _ val _ | .Variant _ _ val _ | .UnOp _ val => fv val
      | .GetDiscriminant place none => Except.bind (fp place) pure
      | .Load place | .AddrOf place _ => fp place
      | .GetDiscriminant _ (some _) => pure []
      | .BinOp _ l r => do let ps1 ← fv l; let ps2 ← fv r; pure (ps1 ++ ps2))
    (hfp : ∀ p, fp p = match p with
      | .Local _ | .Global _ _ _ => pure []
      | .Deref operand _ => fv operand
      | .Field root _ | .Downcast root _ _ => fp root
      | .Index root index => do let ps1 ← fp root; let ps2 ← fv index; pure (ps1 ++ ps2))
    (hfvl : ∀ vs, fvl vs = match vs with
      | [] => pure []
      | v :: rest => do let ps1 ← fv v; let ps2 ← fvl rest; pure (ps1 ++ ps2)) :
    dps = [] := by
  have ⟨hp, _, hv⟩ := mutual_noDisc_aux fp fvl fv hfp hfvl hfv
  rw [hcol s0] at hobs
  cases s0 with
  | StorageLive _ | StorageDead _ => cases hobs; rfl
  | Assign d src =>
    simp only [PolyStatement.noTypedGetDisc, Bool.and_eq_true] at hs0
    dsimp only at hobs
    rw [hp d hs0.1, hv src hs0.2] at hobs
    cases hobs; rfl
  | PlaceMention pl | SetDiscriminant pl _ _ | Validate pl _ | Deinit pl =>
    dsimp only at hobs
    rw [hp pl hs0] at hobs
    cases hobs; rfl

private theorem argLoop_noDisc_aux
    (farg : PolyArgumentExpr → Except String (List PolyPlaceExpr))
    (args : List PolyArgumentExpr)
    (hargs : args.all PolyArgumentExpr.noTypedGetDisc = true)
    (hfarg : ∀ a, a.noTypedGetDisc = true → farg a = .ok [])
    (acc : List PolyPlaceExpr) :
    ForIn.forIn args acc (fun a ps => do
      let dps ← farg a
      pure (ForInStep.yield (ps ++ dps))) = .ok acc := by
  induction args generalizing acc with
  | nil => simp [List.forIn_nil, pure, Except.pure]
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hargs
    rw [List.forIn_cons, hfarg a hargs.1]
    simp only [bind, Except.bind, pure, Except.pure, List.append_nil]
    exact ih hargs.2 acc

private theorem mutual_noDisc_term_ok_nil
    (colTerm : PolyTerminator → Except String (List PolyPlaceExpr))
    {fp : PolyPlaceExpr → Except String (List PolyPlaceExpr)}
    {fvl : List PolyValueExpr → Except String (List PolyPlaceExpr)}
    {fv : PolyValueExpr → Except String (List PolyPlaceExpr)}
    {farg : PolyArgumentExpr → Except String (List PolyPlaceExpr)}
    (t0 : PolyTerminator) (ht0 : t0.isPureStandard = true)
    (hcol : ∀ t, t.isPureStandard = true → colTerm t = match t with
      | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => pure []
      | .Switch val _ _ | .StartUnwind val _ => fv val
      | .Intrinsic _ args ret _ => do let ps1 ← fvl args; let ps2 ← fp ret; pure (ps1 ++ ps2)
      | .Call _ _ args ret _ _ => do
        let ps ← ForIn.forIn args ([] : List PolyPlaceExpr) (fun a ps => do
          let dps ← farg a; pure (ForInStep.yield (ps ++ dps)))
        let pr ← fp ret
        pure (ps ++ pr)
      | .CallIndirect fnVal _ args ret _ _ => do
        let ps0 ← fv fnVal
        let ps ← ForIn.forIn args ps0 (fun a ps => do
          let dps ← farg a; pure (ForInStep.yield (ps ++ dps)))
        let pr ← fp ret
        pure (ps ++ pr)
      | .Drop _ _ _ _ _ _ _ _ => pure [])
    (hfarg : ∀ a, farg a = match a with | .ByValue v => fv v | .InPlace p => fp p)
    (hfv : ∀ v, v.noTypedGetDisc = true → fv v = match v with
      | .Constant _ _ | .SizeOf _ | .AlignOf _ => pure []
      | .Tuple elems _ => fvl elems
      | .Repeat val _ _ | .Union _ val _ | .Variant _ _ val _ | .UnOp _ val => fv val
      | .GetDiscriminant place none => Except.bind (fp place) pure
      | .Load place | .AddrOf place _ => fp place
      | .GetDiscriminant _ (some _) => pure []
      | .BinOp _ l r => do let ps1 ← fv l; let ps2 ← fv r; pure (ps1 ++ ps2))
    (hfp : ∀ p, fp p = match p with
      | .Local _ | .Global _ _ _ => pure []
      | .Deref operand _ => fv operand
      | .Field root _ | .Downcast root _ _ => fp root
      | .Index root index => do let ps1 ← fp root; let ps2 ← fv index; pure (ps1 ++ ps2))
    (hfvl : ∀ vs, fvl vs = match vs with
      | [] => pure []
      | v :: rest => do let ps1 ← fv v; let ps2 ← fvl rest; pure (ps1 ++ ps2)) :
    colTerm t0 = .ok [] := by
  have ⟨hp, hvl, hv⟩ := mutual_noDisc_aux fp fvl fv hfp hfvl hfv
  have htNoDisc := PolyTerminator.isPureStandard_noTypedGetDisc ht0
  rw [hcol t0 ht0]
  cases t0 with
  | Goto _ | Unreachable | Return | StopUnwind _ | ResumeUnwind => rfl
  | Switch val _ _ | StartUnwind val _ =>
    dsimp only; rw [hv val htNoDisc]
  | Intrinsic _ args ret _ =>
    simp only [PolyTerminator.noTypedGetDisc, Bool.and_eq_true] at htNoDisc
    dsimp only; rw [hvl args htNoDisc.1, hp ret htNoDisc.2]; rfl
  | Call _ _ args ret _ _ =>
    simp only [PolyTerminator.noTypedGetDisc, Bool.and_eq_true] at htNoDisc
    dsimp only
    rw [argLoop_noDisc_aux farg args htNoDisc.1 (fun a ha => by
      rw [hfarg a]; cases a with | ByValue v => exact hv v ha | InPlace p => exact hp p ha) []]
    have hb1 : ∀ (k : List PolyPlaceExpr → Except String (List PolyPlaceExpr)),
        (Except.ok ([] : List PolyPlaceExpr) >>= k) = k [] := fun _ => rfl
    rw [hb1, hp ret htNoDisc.2]; rfl
  | CallIndirect fnVal _ args ret _ _ =>
    simp only [PolyTerminator.noTypedGetDisc, Bool.and_eq_true] at htNoDisc
    dsimp only
    rw [hv fnVal htNoDisc.1.1]
    have hb1 : ∀ {γ} (x : γ) (k : γ → Except String (List PolyPlaceExpr)),
        (Except.ok x >>= k) = k x := fun _ _ => rfl
    rw [hb1]
    rw [argLoop_noDisc_aux farg args htNoDisc.1.2 (fun a ha => by
      rw [hfarg a]; cases a with | ByValue v => exact hv v ha | InPlace p => exact hp p ha) []]
    rw [hb1, hp ret htNoDisc.2]; rfl
  | Drop _ _ _ _ _ _ _ _ => simp [PolyTerminator.isPureStandard] at ht0

private theorem stmts_loop_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} (fnLocals : SpecMap LocalName Ty)
    (localTrees : List (Nat × PointeeOnlyTree)) (stmts : List PolyStatement)
    (hpure : ∀ s ∈ stmts, s.isPureStandard = true)
    (stepStmt : PolyStatement → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement)))
    (hstep : ∀ s q stp, s ∈ stmts → s.isPureStandard = true → stepStmt s q = .ok stp →
      ∃ ms st1, stp = .yield (st1, q.2 ++ [ms]) ∧
        lowerStmt? T bundle env s q.1 [] ∅ localTrees = .ok (ms, st1))
    (st stMid : MonoState) (acc mStmts : List Statement)
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit stMid)
    (hemb : MonoTables.Embedded stMid prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (hfor : ForIn.forIn stmts (st, acc) stepStmt = .ok (stMid, mStmts)) :
    ∃ suffix, mStmts = acc ++ suffix ∧
      StmtListInst T bundle prog tbl env fnLocals stmts suffix := by
  induction stmts generalizing st stMid acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfor
    rcases hfor with ⟨rfl, rfl⟩
    exact ⟨[], by simp, StmtListInst.nil⟩
  | cons s rest ih =>
    rw [List.forIn_cons] at hfor
    obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hfor
    have hsPure := hpure s (List.mem_cons_self ..)
    obtain ⟨ms, st1, rfl, hs⟩ := hstep s (st, acc) stp (List.mem_cons_self ..) hsPure hstp
    dsimp only at hrest
    have hhpRest : ∀ x ∈ rest, x.isPureStandard = true := fun x hx => hpure x (List.mem_cons_of_mem _ hx)
    have hstepRest : ∀ x q stp', x ∈ rest → x.isPureStandard = true → stepStmt x q = .ok stp' →
        ∃ mx nx, stp' = .yield (nx, q.2 ++ [mx]) ∧
          lowerStmt? T bundle env x q.1 [] ∅ localTrees = .ok (mx, nx) :=
      fun x q stp' hx => hstep x q stp' (List.mem_cons_of_mem _ hx)
    have hrestRaw : MonoState.RawSub st1 stMid := by
      refine list_forIn_except_rel rest (st1, acc ++ [ms]) (stMid, mStmts) _
        (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
        (fun b => MonoState.RawSub.refl b.1)
        (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
        (fun x hx b stp0 hs0 => by
          obtain ⟨mx, nx, hstEq, hxOk⟩ := hstepRest x b stp0 hx (hhpRest x hx) hs0
          cases hstEq; exact lowerStmt?_rawSub T bundle env x b.1 nx mx [] ∅ localTrees hxOk)
        hrest
    have hfit1 : MonoIdsFit st1 := MonoIdsFit.of_rawSub hrestRaw hfit
    rcases lowerStmt?_sub_wf T bundle env s st st1 ms [] ∅ localTrees
        hwf hfit1 hOracle hEnvCyc hEnvNorm hs with ⟨hs1, hwf1⟩
    have hrestSub : MonoState.Sub st1 stMid := by
      refine (list_forIn_except_inv_fit rest (st1, acc ++ [ms]) (stMid, mStmts) _
        (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
        (fun b => MonoState.RawSub.refl b.1)
        (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
        (fun b => MonoIdsFit b.1)
        (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
        (fun b => MonoState.Sub st1 b.1 ∧ MonoState.Wf T bundle b.1)
        ⟨MonoState.Sub.refl st1, hwf1⟩
        (fun x hx b stp0 hs0 => by
          obtain ⟨mx, nx, hstEq, hxOk⟩ := hstepRest x b stp0 hx (hhpRest x hx) hs0
          cases hstEq; exact lowerStmt?_rawSub T bundle env x b.1 nx mx [] ∅ localTrees hxOk)
        (fun x hx b ⟨hsb, hwfb⟩ stp0 hs0 => by
          obtain ⟨mx, nx, rfl, hxOk⟩ := hstepRest x b stp0 hx (hhpRest x hx) hs0
          intro hfb
          rcases lowerStmt?_sub_wf T bundle env x b.1 nx mx [] ∅ localTrees
              hwfb hfb hOracle hEnvCyc hEnvNorm hxOk with ⟨h1, h2⟩
          exact ⟨MonoState.Sub.trans hsb h1, h2⟩)
        hfit hrest).1
    have hemb1 := MonoTables.Embedded.of_sub hrestSub hemb
    have hProm1 := promGlobalsBounded_mono hProm hs1.toRawSub
    have hinstS := lowerStmt?_sound hwf hfit1 hemb1 hfns hOracle hEnvCyc hEnvNorm hProm hs
    rcases ih hhpRest hstepRest st1 stMid (acc ++ [ms]) hwf1 hfit hemb hProm1 hrest
      with ⟨suf, hmEq, hrel⟩
    exact ⟨ms :: suf, by rw [hmEq, List.append_assoc, List.singleton_append],
      StmtListInst.cons s rest ms suf hinstS hrel⟩

private theorem stmts_loop_sub_wf {T : Type} [Target T] {bundle : PolyBundle} {env : MonoEnv}
    (localTrees : List (Nat × PointeeOnlyTree)) (stmts : List PolyStatement)
    (hpure : ∀ s ∈ stmts, s.isPureStandard = true)
    (stepStmt : PolyStatement → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement)))
    (hstep : ∀ s q stp, s ∈ stmts → s.isPureStandard = true → stepStmt s q = .ok stp →
      ∃ ms st1, stp = .yield (st1, q.2 ++ [ms]) ∧
        lowerStmt? T bundle env s q.1 [] ∅ localTrees = .ok (ms, st1))
    (st stMid : MonoState) (acc mStmts : List Statement)
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit stMid)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hfor : ForIn.forIn stmts (st, acc) stepStmt = .ok (stMid, mStmts)) :
    MonoState.Sub st stMid ∧ MonoState.Wf T bundle stMid := by
  refine list_forIn_except_inv_fit stmts (st, acc) (stMid, mStmts) _
    (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
    (fun b => MonoState.RawSub.refl b.1)
    (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
    (fun b => MonoIdsFit b.1)
    (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
    (fun b => MonoState.Sub st b.1 ∧ MonoState.Wf T bundle b.1)
    ⟨MonoState.Sub.refl st, hwf⟩
    (fun x hx b stp0 hs0 => by
      obtain ⟨mx, nx, hstEq, hxOk⟩ := hstep x b stp0 hx (hpure x hx) hs0
      cases hstEq; exact lowerStmt?_rawSub T bundle env x b.1 nx mx [] ∅ localTrees hxOk)
    (fun x hx b ⟨hsb, hwfb⟩ stp0 hs0 => by
      obtain ⟨mx, nx, rfl, hxOk⟩ := hstep x b stp0 hx (hpure x hx) hs0
      intro hfb
      rcases lowerStmt?_sub_wf T bundle env x b.1 nx mx [] ∅ localTrees
          hwfb hfb hOracle hEnvCyc hEnvNorm hxOk with ⟨h1, h2⟩
      exact ⟨MonoState.Sub.trans hsb h1, h2⟩)
    hfit hfor

private theorem stmts_loop_all {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} (fnLocals : SpecMap LocalName Ty)
    (localTrees : List (Nat × PointeeOnlyTree)) (stmts : List PolyStatement)
    (hpure : ∀ s ∈ stmts, s.isPureStandard = true)
    (stepStmt : PolyStatement → MonoState × List Statement →
      Except String (ForInStep (MonoState × List Statement)))
    (st stMid : MonoState) (acc mStmts : List Statement)
    (hfor : ForIn.forIn stmts (st, acc) stepStmt = .ok (stMid, mStmts))
    (hstep : ∀ s q stp, s ∈ stmts → s.isPureStandard = true → stepStmt s q = .ok stp →
      ∃ ms st1, stp = .yield (st1, q.2 ++ [ms]) ∧
        lowerStmt? T bundle env s q.1 [] ∅ localTrees = .ok (ms, st1)) :
    MonoState.RawSub st stMid ∧
    (MonoState.Wf T bundle st → MonoIdsFit stMid →
      OracleNoCycleStubs bundle → EnvNoCycleStubs env → EnvDynKeysNorm env →
      MonoState.Sub st stMid ∧ MonoState.Wf T bundle stMid) ∧
    (MonoState.Wf T bundle st → MonoIdsFit stMid →
      MonoTables.Embedded stMid prog tbl → MonoTables.FnsDefined prog tbl →
      OracleNoCycleStubs bundle → EnvNoCycleStubs env → EnvDynKeysNorm env →
      PromGlobalsBounded (bundleBasePromId bundle) st →
      ∃ suffix, mStmts = acc ++ suffix ∧
        StmtListInst T bundle prog tbl env fnLocals stmts suffix) := by
  refine ⟨?_, fun hwf hfit hOr hCyc hNorm => ?_, fun hwf hfit hemb hfns hOr hCyc hNorm hProm => ?_⟩
  · exact list_forIn_except_rel stmts (st, acc) (stMid, mStmts) _
      (fun b1 b2 => MonoState.RawSub b1.1 b2.1)
      (fun b => MonoState.RawSub.refl b.1)
      (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
      (fun x hx b stp0 hs0 => by
        obtain ⟨mx, nx, hstEq, hxOk⟩ := hstep x b stp0 hx (hpure x hx) hs0
        cases hstEq; exact lowerStmt?_rawSub T bundle env x b.1 nx mx [] ∅ localTrees hxOk)
      hfor
  · exact stmts_loop_sub_wf localTrees stmts hpure stepStmt hstep st stMid acc mStmts
      hwf hfit hOr hCyc hNorm hfor
  · exact stmts_loop_sound fnLocals localTrees stmts hpure stepStmt hstep st stMid acc mStmts
      hwf hfit hemb hfns hOr hCyc hNorm hProm hfor

private theorem blocks_loop_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (fnLocals : SpecMap LocalName Ty)
    (blocks : List (Nat × PolyBasicBlock))
    (hpure : ∀ p ∈ blocks, p.2.isPureStandard = true)
    (hnodup : (blocks.map Prod.fst).Nodup) (hlt : ∀ p ∈ blocks, p.1 < UInt32.size)
    (stepBlk : Nat × PolyBasicBlock →
      SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock →
      Except String (ForInStep (SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock)))
    (hstep : ∀ p (b : SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock) stp,
      p ∈ blocks → p.2.isPureStandard = true → stepBlk p b = .ok stp →
      ∃ cur2 mStmts mTerm,
        stp = .yield (b.1, cur2, b.2.2.1, b.2.2.2.1,
          (b.2.2.2.2.insert ⟨mkName p.1⟩ { statements := mStmts, terminator := mTerm, kind := p.2.kind }).2) ∧
        MonoState.RawSub b.2.1 cur2 ∧
        (MonoState.Wf T bundle b.2.1 → MonoIdsFit cur2 →
          MonoState.Sub b.2.1 cur2 ∧ MonoState.Wf T bundle cur2) ∧
        (MonoState.Wf T bundle b.2.1 → MonoIdsFit cur2 →
          MonoTables.Embedded cur2 prog tbl → MonoTables.FnsDefined prog tbl →
          OracleNoCycleStubs bundle → EnvNoCycleStubs env → EnvDynKeysNorm env →
          PromGlobalsBounded (bundleBasePromId bundle) b.2.1 →
          StmtListInst T bundle prog tbl env fnLocals p.2.statements mStmts ∧
          TermInst T bundle prog tbl env p.2.terminator mTerm))
    (st stFinal : MonoState) (nl0 nlFinal nb0 nbFinal : Nat)
    (initMap blocksMap : SpecMap BbName BasicBlock) (locFinal : SpecMap LocalName Ty)
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit stFinal)
    (hemb : MonoTables.Embedded stFinal prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (hfor : ForIn.forIn blocks (fnLocals, st, nl0, nb0, initMap) stepBlk =
      .ok (locFinal, stFinal, nlFinal, nbFinal, blocksMap)) :
    locFinal = fnLocals ∧
    ∀ bid pbb, (bid, pbb) ∈ blocks → ∃ bb,
      blocksMap.get ⟨mkName bid⟩ = some bb ∧ BlockInst T bundle prog tbl env fnLocals pbb bb := by
  have hPres : ∀ (ys : List (Nat × PolyBasicBlock))
      (loc0 loc1 : SpecMap LocalName Ty) (s0 s1 : MonoState)
      (nl0' nl1' nb0' nb1' : Nat) (m0 m1 : SpecMap BbName BasicBlock) (k : BbName),
      (∀ p ∈ ys, p.2.isPureStandard = true) →
      (∀ p (b : SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock) stp,
        p ∈ ys → p.2.isPureStandard = true → stepBlk p b = .ok stp →
        ∃ cur2 mStmts mTerm,
          stp = .yield (b.1, cur2, b.2.2.1, b.2.2.2.1,
            (b.2.2.2.2.insert ⟨mkName p.1⟩ { statements := mStmts, terminator := mTerm, kind := p.2.kind }).2)) →
      ForIn.forIn ys (loc0, s0, nl0', nb0', m0) stepBlk = .ok (loc1, s1, nl1', nb1', m1) →
      loc1 = loc0 ∧ ((∀ p ∈ ys, (⟨mkName p.1⟩ : BbName) ≠ k) → m1.get k = m0.get k) := by
    intro ys
    induction ys with
    | nil =>
      intro loc0 loc1 s0 s1 nl0' nl1' nb0' nb1' m0 m1 k _ _ hr
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, _, _, _, rfl⟩
      exact ⟨rfl, fun _ => rfl⟩
    | cons y ytl iy =>
      intro loc0 loc1 s0 s1 nl0' nl1' nb0' nb1' m0 m1 k hpy hsy hr
      rw [List.forIn_cons] at hr
      obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hr
      obtain ⟨cur2, mStmts, mTerm, rfl⟩ := hsy y (loc0, s0, nl0', nb0', m0) stp
        (List.mem_cons_self ..) (hpy y (List.mem_cons_self ..)) hstp
      dsimp only at hrest
      have ⟨hloc, hget⟩ := iy loc0 loc1 cur2 s1 nl0' nl1' nb0' nb1'
        ((m0.insert ⟨mkName y.1⟩ { statements := mStmts, terminator := mTerm, kind := y.2.kind }).2) m1 k
        (fun p hp => hpy p (List.mem_cons_of_mem _ hp))
        (fun p b s hp => hsy p b s (List.mem_cons_of_mem _ hp))
        hrest
      refine ⟨hloc, fun hne => ?_⟩
      rw [hget (fun p hp => hne p (List.mem_cons_of_mem _ hp))]
      exact specMap_get_insert_ne m0 (hne y (List.mem_cons_self ..)) _
  induction blocks generalizing st nl0 nb0 initMap with
  | nil =>
    have hLoc : locFinal = fnLocals :=
      (hPres [] fnLocals locFinal st stFinal nl0 nlFinal nb0 nbFinal initMap blocksMap ⟨mkName 0⟩
        hpure (fun p _ _ hp => nomatch hp) hfor).1
    exact ⟨hLoc, fun _ _ hmem => by cases hmem⟩
  | cons hd tl ih =>
    rcases hd with ⟨bid0, blk0⟩
    rw [List.forIn_cons] at hfor
    obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hfor
    have hPure0 := hpure (bid0, blk0) (List.mem_cons_self ..)
    obtain ⟨cur2, mStmts0, mTerm0, rfl, hraw0, hsubwf0, hinst0⟩ :=
      hstep (bid0, blk0) (fnLocals, st, nl0, nb0, initMap) stp (List.mem_cons_self ..) hPure0 hstp
    dsimp only at hrest
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hlt0 : bid0 < UInt32.size := hlt (bid0, blk0) (List.mem_cons_self ..)
    have hltTl : ∀ p ∈ tl, p.1 < UInt32.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hPureTl : ∀ p ∈ tl, p.2.isPureStandard = true := fun p hp => hpure p (List.mem_cons_of_mem _ hp)
    have hstepTl : ∀ p (b : SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock) stp0,
        p ∈ tl → p.2.isPureStandard = true → stepBlk p b = .ok stp0 →
        ∃ c2 ms mt,
          stp0 = .yield (b.1, c2, b.2.2.1, b.2.2.2.1,
            (b.2.2.2.2.insert ⟨mkName p.1⟩ { statements := ms, terminator := mt, kind := p.2.kind }).2) ∧
          MonoState.RawSub b.2.1 c2 ∧
          (MonoState.Wf T bundle b.2.1 → MonoIdsFit c2 →
            MonoState.Sub b.2.1 c2 ∧ MonoState.Wf T bundle c2) ∧
          (MonoState.Wf T bundle b.2.1 → MonoIdsFit c2 →
            MonoTables.Embedded c2 prog tbl → MonoTables.FnsDefined prog tbl →
            OracleNoCycleStubs bundle → EnvNoCycleStubs env → EnvDynKeysNorm env →
            PromGlobalsBounded (bundleBasePromId bundle) b.2.1 →
            StmtListInst T bundle prog tbl env fnLocals p.2.statements ms ∧
            TermInst T bundle prog tbl env p.2.terminator mt) :=
      fun p b stp0 hp => hstep p b stp0 (List.mem_cons_of_mem _ hp)
    have hrestRaw : MonoState.RawSub cur2 stFinal := by
      refine list_forIn_except_rel tl (fnLocals, cur2, nl0, nb0, _) (locFinal, stFinal, nlFinal, nbFinal, blocksMap) _
        (fun b1 b2 => MonoState.RawSub b1.2.1 b2.2.1)
        (fun b => MonoState.RawSub.refl b.2.1)
        (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
        (fun x hx b stp0 hs0 => by
          obtain ⟨c2, _, _, rfl, hrawX, _, _⟩ := hstepTl x b stp0 hx (hPureTl x hx) hs0
          exact hrawX)
        hrest
    have hfit2 : MonoIdsFit cur2 := MonoIdsFit.of_rawSub hrestRaw hfit
    rcases hsubwf0 hwf hfit2 with ⟨hs2, hwf2⟩
    have hrestSub : MonoState.Sub cur2 stFinal := by
      refine (list_forIn_except_inv_fit tl (fnLocals, cur2, nl0, nb0, _) (locFinal, stFinal, nlFinal, nbFinal, blocksMap) _
        (fun b1 b2 => MonoState.RawSub b1.2.1 b2.2.1)
        (fun b => MonoState.RawSub.refl b.2.1)
        (fun x y z h1 h2 => MonoState.RawSub.trans h1 h2)
        (fun b => MonoIdsFit b.2.1)
        (fun b1 b2 hr hf => MonoIdsFit.of_rawSub hr hf)
        (fun b => MonoState.Sub cur2 b.2.1 ∧ MonoState.Wf T bundle b.2.1)
        ⟨MonoState.Sub.refl cur2, hwf2⟩
        (fun x hx b stp0 hs0 => by
          obtain ⟨c2, _, _, rfl, hrawX, _, _⟩ := hstepTl x b stp0 hx (hPureTl x hx) hs0
          exact hrawX)
        (fun x hx b ⟨hsb, hwfb⟩ stp0 hs0 => by
          obtain ⟨c2, _, _, rfl, _, hswX, _⟩ := hstepTl x b stp0 hx (hPureTl x hx) hs0
          intro hfb
          rcases hswX hwfb hfb with ⟨h1, hwfEnd⟩
          exact ⟨MonoState.Sub.trans hsb h1, hwfEnd⟩)
        hfit hrest).1
    have hemb2 := MonoTables.Embedded.of_sub hrestSub hemb
    have hProm2 := promGlobalsBounded_mono hProm hs2.toRawSub
    obtain ⟨hstmtsRel, htermInst⟩ := hinst0 hwf hfit2 hemb2 hfns hOracle hEnvCyc hEnvNorm hProm
    have ihRes := ih hPureTl hnodup.2 hltTl hstepTl cur2 nl0 nb0 _ hwf2 hProm2 hrest
    refine ⟨ihRes.1, fun bid pbb hmem => ?_⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      let bb0 : BasicBlock := { statements := mStmts0, terminator := mTerm0, kind := blk0.kind }
      refine ⟨bb0, ?_, ⟨hstmtsRel, htermInst, rfl⟩⟩
      have hGet := (hPres tl fnLocals locFinal cur2 stFinal nl0 nlFinal nb0 nbFinal
        (initMap.insert ⟨mkName bid0⟩ bb0).2 blocksMap ⟨mkName bid0⟩ hPureTl
        (fun p b stp0 hp hpP hs0 => by
          obtain ⟨c2, ms, mt, heqS, _, _, _⟩ := hstepTl p b stp0 hp hpP hs0
          exact ⟨c2, ms, mt, heqS⟩)
        hrest).2 (fun p hp hpeq =>
          have hne : p.1 ≠ bid0 := fun hpeq' =>
            hnodup.1 (by rw [← hpeq']; exact List.mem_map_of_mem (f := Prod.fst) hp)
          bbName_mkName_ne (hltTl p hp) hlt0 hne hpeq)
      rw [hGet]
      exact specMap_get_insert_self initMap ⟨mkName bid0⟩ bb0
    · exact ihRes.2 bid pbb htl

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

private theorem ite_error_bind_elim {α : Type} {P Q : Prop} [Decidable P] [Decidable Q]
    {err : Except String Unit} {k : Except String α} {r : α}
    (h : (if P then (if Q then (err >>= fun _ => k) else k) else k) = .ok r) :
    k = .ok r := by
  by_cases hp : P
  · by_cases hq : Q
    · simp only [hp, hq, ↓reduceIte] at h
      obtain ⟨_, _, hk⟩ := except_bind_ok h
      exact hk
    · simp only [hp, hq, ↓reduceIte] at h; exact h
  · simp only [hp, ↓reduceIte] at h; exact h

theorem instantiatePolyFunction?_sound {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv}
    {st st' : MonoState} {fn : Function}
    (hsop : pf.specialOp? = none) (_hprom : pf.promotedLocals = [])
    (hcik : pf.constInitKind = .None)
    (hlocNodup : (pf.locals.map Prod.fst).Nodup) (hlocLt : ∀ p ∈ pf.locals, p.1 < UInt32.size)
    (hblkNodup : (pf.blocks.map Prod.fst).Nodup) (hblkLt : ∀ p ∈ pf.blocks, p.1 < UInt32.size)
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env } st = .ok (fn, st'))
    (hpure : pf.isPureStandard = true := by rfl) :
    StandardFunInst T bundle prog tbl pf env fn := by
  unfold instantiatePolyFunction? at h; try dsimp only at h
  have h := ite_error_bind_elim h
  rw [hsop] at h; dsimp only at h
  obtain ⟨resLocals, hlocFor, h⟩ := except_bind_ok h
  have hlocWf : MonoState.Sub st resLocals.2.2 ∧ MonoState.WfPending T bundle [] resLocals.2.2 :=
    list_forIn_except_inv _ _ resLocals _
      (fun p => MonoState.Sub st p.2.2 ∧ MonoState.WfPending T bundle [] p.2.2)
      ⟨MonoState.Sub.refl st, hwf⟩
      (fun x _hx p ⟨hpSub, hpWf⟩ step hstep => by
        try dsimp only at hstep
        obtain ⟨mTy, _, hstep⟩ := except_bind_ok hstep
        split at hstep <;> ·
          cases hstep
          dsimp only
          let P (a b : MonoState) : Prop := MonoState.Sub a b ∧ MonoState.WfPending T bundle [] b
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
      hlocFor
  rw [hcik] at h
  simp (config := { zeta := false }) only [List.isEmpty_nil, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
  try dsimp only at h
  obtain ⟨⟨locFinal, stFinal, nlFinal, nbFinal, blocksMap⟩, hblkFor, h⟩ := except_bind_ok h
  try dsimp only at h
  have h' := except_pure_ok_eq h; cases h'
  have hlocLookup : ∀ lid pty, (lid, pty) ∈ pf.locals →
      ∃ mTy, resolvePolyTy? T bundle env pty = .ok mTy ∧ resLocals.1.get ⟨mkName lid⟩ = some mTy :=
    specMap_insert_prod_loop_get
      (fun id => (⟨mkName id⟩ : LocalName)) (fun _ _ h1 h2 hne => localName_mkName_ne h1 h2 hne)
      pf.locals hlocNodup hlocLt (resolvePolyTy? T bundle env) _
      (fun p acc stp hstp => by
        try dsimp only at hstp
        obtain ⟨r, hr, hstp'⟩ := except_bind_ok hstp
        have hty : resolvePolyTy? T bundle env p.2 = .ok r.ty := by
          simp [resolvePolyTy?, Functor.map, Except.map, hr]
        split at hstp' <;> exact ⟨r.ty, _, hty, (except_pure_ok_eq hstp').symm⟩)
      SpecMap.empty ([], st) resLocals hlocFor
  have hpureBlks : ∀ p ∈ pf.blocks, p.2.isPureStandard = true :=
    fun p hp => List.all_eq_true.mp hpure p hp
  have hblkRes := blocks_loop_sound resLocals.1 pf.blocks hpureBlks hblkNodup hblkLt _
    (fun p b stp hp hpPure hstepBlk => by
      rcases p with ⟨bid, blk⟩
      simp only [PolyBasicBlock.isPureStandard, Bool.and_eq_true] at hpPure
      have hpStmts : ∀ s ∈ blk.statements, s.isPureStandard = true :=
        fun s hs => List.all_eq_true.mp hpPure.1 s hs
      have hpTerm : blk.terminator.isPureStandard = true := hpPure.2
      try dsimp only at hstepBlk
      obtain ⟨resIn, hstmts, hstepBlk⟩ := except_bind_ok hstepBlk
      have hStmtsAll := stmts_loop_all (T := T) (bundle := bundle) (prog := prog) (tbl := tbl) (env := env)
        resLocals.1 resLocals.2.1 blk.statements hpStmts _
        b.2.1 resIn.1 [] resIn.2 hstmts
        (fun s q stp0 hsMem hsPure hs0 => by
          try dsimp only at hs0
          have hEmpty : (∅ : Std.HashSet Nat).isEmpty = true := rfl
          have hs0' := except_ite_true_elim (by
            cases s with
            | Validate vp fnEntry =>
              simp only [hEmpty, Bool.not_true, Bool.false_and, Bool.false_or]
              cases fnEntry
              · cases vp with
                | Local _ => simp [PolyStatement.isPureStandard] at hsPure
                | Global _ _ _ | Deref _ _ | Field _ _ | Index _ _ | Downcast _ _ _ => rfl
              · rfl
            | StorageLive _ | StorageDead _ | Assign _ _ | PlaceMention _ | SetDiscriminant _ _ _ | Deinit _ => rfl) hs0
          obtain ⟨dps, hdps, hs0''⟩ := except_bind_ok hs0'
          have hdpsNil : dps = [] := mutual_noDisc_stmt_ok_nil hdps (PolyStatement.isPureStandard_noTypedGetDisc hsPure)
            (fun s' => by cases s' <;> (conv => lhs; whnf) <;> rfl)
            (fun v hv => by
              cases v with
              | GetDiscriminant pl pty? =>
                cases pty? with
                | some _ => contradiction
                | none => (conv => lhs; whnf); try rfl
              | _ => (conv => lhs; whnf); try rfl)
            (fun p => by cases p <;> (conv => lhs; whnf) <;> try rfl)
            (fun vs => by cases vs <;> (conv => lhs; whnf) <;> try rfl)
          subst hdpsNil
          simp only [List.forIn_nil, pure, Except.pure] at hs0''
          have hs0''' : (do
              let (ms, st') ← lowerStmt? T bundle env s q.1 [] ∅ resLocals.2.1
              pure (ForInStep.yield (st', q.2 ++ [ms]))) = .ok stp0 := by
            cases s with
            | Assign dest src =>
              cases src with
              | GetDiscriminant _ pty? =>
                cases pty? with
                | some _ =>
                  dsimp only [PolyStatement.isPureStandard, PolyValueExpr.noTypedGetDisc] at hsPure
                  simp at hsPure
                | none => exact hs0''
              | _ => exact hs0''
            | _ => exact hs0''
          obtain ⟨⟨ms, st1⟩, hls, hs0'''⟩ := except_bind_ok hs0'''
          exact ⟨ms, st1, (except_pure_ok_eq hs0''').symm, hls⟩)
      have finishLowerTerm :
          ∀ (colTerm : PolyTerminator → Except String (List PolyPlaceExpr)),
          (do
            let discPlaces ← colTerm blk.terminator
            let rDp ← ForIn.forIn discPlaces (resIn.1, resIn.2) (fun dp r => do
              let (mDp, stD) ← lowerPlace? T bundle env dp r.1 [] ∅ resLocals.2.1
              pure (ForInStep.yield (stD, r.2 ++ [Statement.PlaceMention mDp])))
            let (mt, st'') ← lowerTerm? T bundle env blk.terminator rDp.1 [] false ∅ [] none resLocals.2.1
            pure (ForInStep.yield (b.1, st'', b.2.2.1, b.2.2.2.1,
              (b.2.2.2.2.insert ⟨mkName bid⟩ { statements := rDp.2, terminator := mt, kind := blk.kind }).2))) = .ok stp →
          colTerm blk.terminator = .ok [] →
          ∃ cur2 mStmts mTerm,
            stp = .yield (b.1, cur2, b.2.2.1, b.2.2.2.1,
              (b.2.2.2.2.insert ⟨mkName bid⟩ { statements := mStmts, terminator := mTerm, kind := blk.kind }).2) ∧
            MonoState.RawSub b.2.1 cur2 ∧
            (MonoState.Wf T bundle b.2.1 → MonoIdsFit cur2 →
              MonoState.Sub b.2.1 cur2 ∧ MonoState.Wf T bundle cur2) ∧
            (MonoState.Wf T bundle b.2.1 → MonoIdsFit cur2 →
              MonoTables.Embedded cur2 prog tbl → MonoTables.FnsDefined prog tbl →
              OracleNoCycleStubs bundle → EnvNoCycleStubs env → EnvDynKeysNorm env →
              PromGlobalsBounded (bundleBasePromId bundle) b.2.1 →
              StmtListInst T bundle prog tbl env resLocals.1 blk.statements mStmts ∧
              TermInst T bundle prog tbl env blk.terminator mTerm) := by
        intro colTerm hRest hColTermNil
        obtain ⟨dpsT, hdpsT, hRest⟩ := except_bind_ok hRest
        rw [hColTermNil] at hdpsT
        cases hdpsT
        simp only [List.forIn_nil, pure, Except.pure, bind, Except.bind] at hRest
        obtain ⟨⟨mt, cur2⟩, hlt, hRest⟩ := except_bind_ok hRest
        have hStpEq := (except_pure_ok_eq hRest).symm
        refine ⟨cur2, resIn.2, mt, hStpEq,
          MonoState.RawSub.trans hStmtsAll.1 (lowerTerm?_rawSub T bundle env blk.terminator resIn.1 cur2 mt [] false ∅ [] resLocals.2.1 hlt),
          fun hwf0 hfit2 => ?_, fun hwf0 hfit2 hemb2 hfns0 hOr0 hCyc0 hNorm0 hProm0 => ?_⟩
        · have hfit1 : MonoIdsFit resIn.1 :=
            MonoIdsFit.of_rawSub (lowerTerm?_rawSub T bundle env blk.terminator resIn.1 cur2 mt [] false ∅ [] resLocals.2.1 hlt) hfit2
          rcases hStmtsAll.2.1 hwf0 hfit1 hOracle hEnvCyc hEnvNorm with ⟨hs1, hwf1⟩
          rcases lowerTerm?_sub_wf T bundle env blk.terminator resIn.1 cur2 mt [] false ∅ [] resLocals.2.1
              hwf1 hfit2 hOracle hEnvCyc hEnvNorm hlt with ⟨hs2, hwf2⟩
          exact ⟨MonoState.Sub.trans hs1 hs2, hwf2⟩
        · have hfit1 : MonoIdsFit resIn.1 :=
            MonoIdsFit.of_rawSub (lowerTerm?_rawSub T bundle env blk.terminator resIn.1 cur2 mt [] false ∅ [] resLocals.2.1 hlt) hfit2
          have hwf1 := (hStmtsAll.2.1 hwf0 hfit1 hOr0 hCyc0 hNorm0).2
          have hs1 := (hStmtsAll.2.1 hwf0 hfit1 hOr0 hCyc0 hNorm0).1
          rcases lowerTerm?_sub_wf T bundle env blk.terminator resIn.1 cur2 mt [] false ∅ [] resLocals.2.1
              hwf1 hfit2 hOr0 hCyc0 hNorm0 hlt with ⟨hs2, _⟩
          have hemb1 := MonoTables.Embedded.of_sub hs2 hemb2
          have hProm1 := promGlobalsBounded_mono hProm0 hs1.toRawSub
          rcases hStmtsAll.2.2 hwf0 hfit1 hemb1 hfns0 hOr0 hCyc0 hNorm0 hProm0
            with ⟨suf, hsuf, hstmtsRel⟩
          simp only [List.nil_append] at hsuf; subst hsuf
          exact ⟨hstmtsRel, lowerTerm?_sound hwf1 hfit2 hemb2 hfns0 hOr0 hCyc0 hNorm0 hProm1 hlt⟩
      by_cases hCall : ∃ callee cc args ret nextOpt unwindOpt,
          blk.terminator = .Call callee cc args ret nextOpt unwindOpt
      · rcases hCall with ⟨callee, cc, args, ret, nextOpt, unwindOpt, htermCase⟩
        rw [htermCase] at hstepBlk hpTerm
        dsimp only at hstepBlk
        obtain ⟨rc, hrc, hstepBlk⟩ := except_bind_ok hstepBlk
        have hneNoop : rc ≠ .noopDestruct := by
          cases callee with
          | Trait _ _ _ _ _ _ => simp [PolyTerminator.isPureStandard] at hpTerm
          | StaticInitAddr _ => unfold resolveCalleeFull? at hrc; cases hrc; intro h0; cases h0
          | Fun _ =>
            unfold resolveCalleeFull? at hrc; dsimp only at hrc
            obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
            obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
            obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
            cases except_pure_ok_eq hrc; intro h0; cases h0
          | TraitConstInit _ _ =>
            unfold resolveCalleeFull? at hrc; dsimp only at hrc
            obtain ⟨rr, _, hrc⟩ := except_bind_ok hrc
            cases rr <;> try (cases hrc; done)
            dsimp only at hrc
            obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
            split at hrc <;> try (cases hrc; done)
            split at hrc <;> try (cases hrc; done)
            obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
            obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
            obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
            split at hrc
            · split at hrc
              · obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
                cases except_pure_ok_eq hrc; intro h0; cases h0
              · obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
                obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
                obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
                obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
                cases except_pure_ok_eq hrc; intro h0; cases h0
            · split at hrc <;> try (cases hrc; done)
              obtain ⟨_, _, hrc⟩ := except_bind_ok hrc
              split at hrc <;> (cases hrc; try (intro h0; cases h0))
        rw [← htermCase] at hstepBlk hpTerm
        refine finishLowerTerm _ (by
          cases rc with
          | noopDestruct => exact absurd rfl hneNoop
          | _ => exact hstepBlk) (mutual_noDisc_term_ok_nil _ blk.terminator hpTerm
          (fun t ht => by
            cases t with
            | Drop _ _ _ _ _ _ _ _ => simp [PolyTerminator.isPureStandard] at ht
            | _ => (conv => lhs; whnf); try rfl)
          (fun a => by cases a <;> (conv => lhs; whnf) <;> try rfl)
          (fun v hv => by
            cases v with
            | GetDiscriminant pl pty? =>
              cases pty? with
              | some _ => contradiction
              | none => (conv => lhs; whnf); try rfl
            | _ => (conv => lhs; whnf); try rfl)
          (fun p => by cases p <;> (conv => lhs; whnf) <;> try rfl)
          (fun vs => by cases vs <;> (conv => lhs; whnf) <;> try rfl))
      · have hnc : ∀ c cc a r n u, blk.terminator ≠ .Call c cc a r n u :=
          fun c cc a r n u heq => hCall ⟨c, cc, a, r, n, u, heq⟩
        split at hstepBlk
        · have heq : ∃ p t c n u a s d, blk.terminator = .Drop p t c n u a s d :=
            ⟨_, _, _, _, _, _, _, _, by assumption⟩
          rcases heq with ⟨p, t, c, n, u, a, s, d, heq⟩
          rw [heq] at hpTerm
          simp [PolyTerminator.isPureStandard] at hpTerm
        · exfalso; apply hCall; exact ⟨_, _, _, _, _, _, by assumption⟩
        · refine finishLowerTerm _ hstepBlk (mutual_noDisc_term_ok_nil _ blk.terminator hpTerm
            (fun t ht => by
              cases t with
              | Drop _ _ _ _ _ _ _ _ => simp [PolyTerminator.isPureStandard] at ht
              | _ => (conv => lhs; whnf); try rfl)
            (fun a => by cases a <;> (conv => lhs; whnf) <;> try rfl)
            (fun v hv => by
              cases v with
              | GetDiscriminant pl pty? =>
                cases pty? with
                | some _ => contradiction
                | none => (conv => lhs; whnf); try rfl
              | _ => (conv => lhs; whnf); try rfl)
            (fun p => by cases p <;> (conv => lhs; whnf) <;> try rfl)
            (fun vs => by cases vs <;> (conv => lhs; whnf) <;> try rfl)))
    resLocals.2.2 st' _ _ _ _ SpecMap.empty blocksMap _ hlocWf.2 hfit hemb hfns
    hOracle hEnvCyc hEnvNorm (promGlobalsBounded_mono hProm hlocWf.1.toRawSub) hblkFor
  have hResOuterLoc := hblkRes.1
  subst hResOuterLoc
  refine
    { args_eq := rfl
      ret_eq := rfl
      start_eq := rfl
      cc_eq := rfl
      iw_eq := rfl
      locals_ok := fun lid pty hmem => by
        rcases hlocLookup lid pty hmem with ⟨mTy, hmTy, hget⟩
        unfold resolvePolyTy? at hmTy
        simp only [Functor.map, Except.map] at hmTy
        cases hr : resolvePoly? T bundle env pty false with
        | error e => rw [hr] at hmTy; cases hmTy
        | ok rty =>
          rw [hr] at hmTy; cases hmTy
          exact ⟨rty, rfl, hget⟩
      blocks_ok := hblkRes.2 }

inductive FunInstFull (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (fn : Function) : Prop where
  | ofFunInst : FunInst T bundle prog tbl pf env fn → FunInstFull T bundle prog tbl pf env fn
  | extendedBody (st1 : MonoState) (localTrees : List (Nat × PointeeOnlyTree))
      (baseLocals : SpecMap LocalName Ty) (nextLid nextBid : Nat) :
      pf.specialOp? = none →
      pf.promotedLocals = [] →
      pf.constInitKind = .None →
      pf.isPureStandard = false →
      MonoTables.Embedded st1 prog tbl →
      PromGlobalsBounded (bundleBasePromId bundle) st1 →
      st1.nextPromotedGlobalId < UInt32.size →
      fn.args = pf.args.map (fun id => ⟨mkName id⟩) →
      fn.ret = ⟨mkName pf.ret⟩ →
      fn.start = ⟨mkName pf.start⟩ →
      fn.calling_convention = pf.callingConvention →
      fn.implicit_writes = pf.implicitWrites →
      PromPolyLocalsWf T bundle env pf baseLocals →
      PromPolyLocalTreesWf T bundle env pf localTrees →
      PromBlocksWf T bundle prog tbl env [] false localTrees (specUwKindOf pf.blocks) pf.blocks
        baseLocals (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
        (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
        fn.locals nextLid nextBid fn.blocks →
      FunInstFull T bundle prog tbl pf env fn

theorem FunInstFull.toFunInst {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (h : FunInstFull T bundle prog tbl pf env fn)
    (hpure : pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None ∨ pf.specialOp?.isSome ∨ pf.isPureStandard = true) :
    FunInst T bundle prog tbl pf env fn := by
  cases h with
  | ofFunInst hf => exact hf
  | extendedBody _ _ _ _ _ hsop hprom hcik hnp =>
    rcases hpure with hne | hnc | hs | hp
    · exact absurd hprom hne
    · exact absurd hcik hnc
    · simp [hsop] at hs
    · rw [hp] at hnp; cases hnp

theorem FunInstFull.asStandard {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (h : FunInstFull T bundle prog tbl pf env fn)
    (hsop : pf.specialOp? = none) (hprom : pf.promotedLocals = [])
    (hcik : pf.constInitKind = .None) (hpure : pf.isPureStandard = true := by rfl) :
    StandardFunInst T bundle prog tbl pf env fn := by
  have hf := h.toFunInst (Or.inr (Or.inr (Or.inr hpure)))
  cases hf with
  | standard _ _ _ hstd => exact hstd
  | specialOp sop hs => rw [hsop] at hs; cases hs
  | promoted hsop' hne =>
    rcases hne with hne1 | hne2
    · exact absurd hprom hne1
    · exact absurd hcik hne2

theorem instantiatePolyFunction?_funInst {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv}
    {st st' : MonoState} {fn : Function}
    (hfunIn : findFun? bundle pf.id = .ok pf)
    (hlocNodup : (pf.locals.map Prod.fst).Nodup) (hlocLt : ∀ p ∈ pf.locals, p.1 < UInt32.size)
    (hblkNodup : (pf.blocks.map Prod.fst).Nodup) (hblkLt : ∀ p ∈ pf.blocks, p.1 < UInt32.size)
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env } st = .ok (fn, st')) :
    FunInstFull T bundle prog tbl pf env fn := by
  cases hsop : pf.specialOp? with
  | some sop =>
    exact .ofFunInst (FunInst.specialOp sop hsop ⟨st, st', h, hemb⟩)
  | none =>
    cases hprom : pf.promotedLocals with
    | cons _ _ =>
      exact .ofFunInst (FunInst.promoted hsop (Or.inl (by simp [hprom])) hfunIn hOracle hEnvCyc hEnvNorm
        ⟨st, st', false, hwf.toCachesCoherent, hProm, hfit.prom_lt, h, hemb⟩)
    | nil =>
      cases hcik : pf.constInitKind with
      | None =>
        cases hpure : pf.isPureStandard with
        | true =>
          exact .ofFunInst (FunInst.standard hsop hprom hcik
            (instantiatePolyFunction?_sound hsop hprom hcik hlocNodup hlocLt hblkNodup hblkLt
              hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm h hpure))
        | false =>
          obtain ⟨hraw, localTrees, baseLocals, nextLid, nextBid,
              hargs, hret, hstart, hcc, hiw, hlocsWf, htreesWf, hblksWf⟩ :=
            instantiatePolyFunction?_regularBody_blocksWf hsop hwf.toCachesCoherent hcik h hemb
          have hblksWf' : PromBlocksWf T bundle prog tbl env [] false localTrees (specUwKindOf pf.blocks) pf.blocks
              baseLocals (1 + pf.locals.foldl (fun m p => max m p.1) (pf.args.foldl max pf.ret))
              (1 + pf.blocks.foldl (fun m p => max m p.1) pf.start) SpecMap.empty
              fn.locals nextLid nextBid fn.blocks := by
            have hb : (false || (pf.constInitKind != .None)) = false := by rw [hcik]; rfl
            exact hb ▸ hblksWf
          exact .extendedBody st' localTrees baseLocals nextLid nextBid hsop hprom hcik hpure
            hemb (promGlobalsBounded_mono hProm hraw) hfit.prom_lt
            hargs hret hstart hcc hiw hlocsWf htreesWf hblksWf'
      | ConstOrPromoted =>
        exact .ofFunInst (FunInst.promoted hsop (Or.inr (by simp [hcik])) hfunIn hOracle hEnvCyc hEnvNorm
          ⟨st, st', false, hwf.toCachesCoherent, hProm, hfit.prom_lt, h, hemb⟩)
      | StaticInit =>
        exact .ofFunInst (FunInst.promoted hsop (Or.inr (by simp [hcik])) hfunIn hOracle hEnvCyc hEnvNorm
          ⟨st, st', false, hwf.toCachesCoherent, hProm, hfit.prom_lt, h, hemb⟩)

theorem instantiatePolyFunction?_funInst_pure {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv}
    {st st' : MonoState} {fn : Function}
    (hfunIn : findFun? bundle pf.id = .ok pf)
    (hlocNodup : (pf.locals.map Prod.fst).Nodup) (hlocLt : ∀ p ∈ pf.locals, p.1 < UInt32.size)
    (hblkNodup : (pf.blocks.map Prod.fst).Nodup) (hblkLt : ∀ p ∈ pf.blocks, p.1 < UInt32.size)
    (hwf : MonoState.Wf T bundle st) (hfit : MonoIdsFit st')
    (hemb : MonoTables.Embedded st' prog tbl) (hfns : MonoTables.FnsDefined prog tbl)
    (hOracle : OracleNoCycleStubs bundle)
    (hEnvCyc : EnvNoCycleStubs env) (hEnvNorm : EnvDynKeysNorm env)
    (hProm : PromGlobalsBounded (bundleBasePromId bundle) st)
    (h : instantiatePolyFunction? T bundle pf { funId := pf.id, env } st = .ok (fn, st'))
    (hpure : pf.isPureStandard = true := by rfl) :
    FunInst T bundle prog tbl pf env fn :=
  (instantiatePolyFunction?_funInst hfunIn hlocNodup hlocLt hblkNodup hblkLt
    hwf hfit hemb hfns hOracle hEnvCyc hEnvNorm hProm h).toFunInst
    (Or.inr (Or.inr (Or.inr hpure)))

end LoweringSound

/-! ## Section 3: Worklist-Head Equivalence and `WorklistStepInv` -/

section WorklistStepSection

/-- Preserves existing worklist items and guarantees any newly assigned entry is in `s2.worklist`. -/
structure WorklistStepInv (s1 s2 : MonoState) : Prop where
  wl_ext  : ∀ p ∈ s1.worklist, p ∈ s2.worklist
  ass_new : ∀ p ∈ s2.assigned, p ∈ s1.assigned ∨ p ∈ s2.worklist

theorem WorklistStepInv.refl (s : MonoState) : WorklistStepInv s s where
  wl_ext _ h := h
  ass_new _ h := Or.inl h

theorem WorklistStepInv.trans {s1 s2 s3 : MonoState}
    (h12 : WorklistStepInv s1 s2) (h23 : WorklistStepInv s2 s3) :
    WorklistStepInv s1 s3 where
  wl_ext p hp := h23.wl_ext p (h12.wl_ext p hp)
  ass_new p hp := by
    rcases h23.ass_new p hp with h2 | hw
    · rcases h12.ass_new p h2 with h1 | hw2
      · exact Or.inl h1
      · exact Or.inr (h23.wl_ext p hw2)
    · exact Or.inr hw

abbrev withWlHead (hd : MonoKey × FnName) (s : MonoState) : MonoState :=
  { s with worklist := hd :: s.worklist }

private theorem except_ite_throw_bind_ok {α : Type} {P : Prop} [Decidable P] {err : String}
    {f : PUnit → Except String α} {rest : Except String α} {a : α}
    (h : (if P then (throw err : Except String PUnit) >>= f else rest) = .ok a) :
    ¬ P ∧ rest = .ok a := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h
    cases h
  · simp only [hp, ↓reduceIte] at h
    exact ⟨hp, h⟩

private theorem except_match_ok {α β : Type} {e : Except String α}
    {f : α → Except String β} {b : β}
    (h : (match e with | Except.error err => Except.error err | Except.ok a => f a) = Except.ok b) :
    ∃ a, e = Except.ok a ∧ f a = Except.ok b := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_ite_throw_match_ok {α : Type} {P : Prop} [Decidable P] {err : String}
    {f : PUnit → Except String α} {rest : Except String α} {a : α}
    (h : (if P then (match (throw err : Except String PUnit) with
        | Except.error e => Except.error e | Except.ok v => f v) else rest) = .ok a) :
    ¬ P ∧ rest = .ok a := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    cases h
  · simp only [hp, ↓reduceIte] at h
    exact ⟨hp, h⟩

private theorem except_pure_bind_eq {α β : Type} (x : α) (f : α → Except String β) :
    (pure x >>= f) = f x := rfl

private theorem list_forIn_worklist_step {α β : Type} (xs : List α)
    (step : α → MonoState × β → Except String (ForInStep (MonoState × β)))
    (hd : MonoKey × FnName)
    (hStep : ∀ a ∈ xs, ∀ s b stp, step a (s, b) = .ok stp →
      match stp with
      | .done (s', b') => WorklistStepInv s s' ∧ step a (withWlHead hd s, b) = .ok (.done (withWlHead hd s', b'))
      | .yield (s', b') => WorklistStepInv s s' ∧ step a (withWlHead hd s, b) = .ok (.yield (withWlHead hd s', b')))
    (s0 sFinal : MonoState) (b0 bFinal : β)
    (hRun : ForIn.forIn xs (s0, b0) step = .ok (sFinal, bFinal)) :
    WorklistStepInv s0 sFinal ∧
    ForIn.forIn xs (withWlHead hd s0, b0) step = .ok (withWlHead hd sFinal, bFinal) := by
  induction xs generalizing s0 b0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRun ⊢
    rcases hRun with ⟨rfl, rfl⟩
    exact ⟨WorklistStepInv.refl _, rfl, rfl⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun ⊢
    obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hRun
    have hxs := hStep x (List.mem_cons_self ..) s0 b0 stp hstp
    cases stp with
    | done p =>
      rcases p with ⟨s1, b1⟩
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrest ⊢
      rcases hrest with ⟨rfl, rfl⟩
      exact ⟨hinv, rfl, rfl⟩
    | yield p =>
      rcases p with ⟨s1, b1⟩
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind]
      rcases ih (fun a ha => hStep a (List.mem_cons_of_mem _ ha)) s1 b1 hrest with ⟨hinv2, hw2⟩
      exact ⟨WorklistStepInv.trans hinv hinv2, hw2⟩

private theorem addWarning_worklist_step (st : MonoState) (msg : String) (hd : MonoKey × FnName) :
    WorklistStepInv st (addWarning st msg) ∧
    addWarning (withWlHead hd st) msg = withWlHead hd (addWarning st msg) := by
  unfold addWarning
  dsimp only
  split
  · exact ⟨WorklistStepInv.refl st, rfl⟩
  · exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩

private theorem addWarning_wl_compose {s0 s1 s1w : MonoState} (msg : String) (hd : MonoKey × FnName)
    (h : WorklistStepInv s0 s1 ∧ s1w = withWlHead hd s1) :
    WorklistStepInv s0 (addWarning s1 msg) ∧ addWarning s1w msg = withWlHead hd (addWarning s1 msg) := by
  have ha := addWarning_worklist_step s1 msg hd
  refine ⟨WorklistStepInv.trans h.1 ha.1, ?_⟩
  rw [h.2, ha.2]

private theorem list_foldl_wl_step {α : Type} (xs : List α)
    (f : MonoState → α → MonoState) (hd : MonoKey × FnName)
    (hf : ∀ s a, WorklistStepInv s (f s a) ∧ f (withWlHead hd s) a = withWlHead hd (f s a))
    (s0 init initW : MonoState)
    (h1 : WorklistStepInv s0 init ∧ initW = withWlHead hd init) :
    WorklistStepInv s0 (xs.foldl f init) ∧
    xs.foldl f initW = withWlHead hd (xs.foldl f init) := by
  induction xs generalizing s0 init initW with
  | nil => exact h1
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have h2 := hf init x
    refine ih s0 (f init x) (f initW x) ⟨WorklistStepInv.trans h1.1 h2.1, ?_⟩
    rw [h1.2, h2.2]

private theorem list_forIn_snd_worklist_step {α β : Type} (xs : List α)
    (step : α → β × MonoState → Except String (ForInStep (β × MonoState)))
    (hd : MonoKey × FnName)
    (hStep : ∀ a ∈ xs, ∀ b s stp, step a (b, s) = .ok stp →
      match stp with
      | .done (b', s') => WorklistStepInv s s' ∧ step a (b, withWlHead hd s) = .ok (.done (b', withWlHead hd s'))
      | .yield (b', s') => WorklistStepInv s s' ∧ step a (b, withWlHead hd s) = .ok (.yield (b', withWlHead hd s')))
    (b0 bFinal : β) (s0 sFinal : MonoState)
    (hRun : ForIn.forIn xs (b0, s0) step = .ok (bFinal, sFinal)) :
    WorklistStepInv s0 sFinal ∧
    ForIn.forIn xs (b0, withWlHead hd s0) step = .ok (bFinal, withWlHead hd sFinal) := by
  induction xs generalizing b0 s0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRun ⊢
    rcases hRun with ⟨rfl, rfl⟩
    exact ⟨WorklistStepInv.refl _, rfl, rfl⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun ⊢
    obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hRun
    have hxs := hStep x (List.mem_cons_self ..) b0 s0 stp hstp
    cases stp with
    | done p =>
      rcases p with ⟨b1, s1⟩
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrest ⊢
      rcases hrest with ⟨rfl, rfl⟩
      exact ⟨hinv, rfl, rfl⟩
    | yield p =>
      rcases p with ⟨b1, s1⟩
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind]
      rcases ih (fun a ha => hStep a (List.mem_cons_of_mem _ ha)) b1 s1 hrest with ⟨hinv2, hw2⟩
      exact ⟨WorklistStepInv.trans hinv hinv2, hw2⟩

private theorem list_forIn_trd_worklist_step {α β γ : Type} (xs : List α)
    (step : α → β × γ × MonoState → Except String (ForInStep (β × γ × MonoState)))
    (hd : MonoKey × FnName)
    (hStep : ∀ a ∈ xs, ∀ b c s stp, step a (b, c, s) = .ok stp →
      match stp with
      | .done (b', c', s') => WorklistStepInv s s' ∧ step a (b, c, withWlHead hd s) = .ok (.done (b', c', withWlHead hd s'))
      | .yield (b', c', s') => WorklistStepInv s s' ∧ step a (b, c, withWlHead hd s) = .ok (.yield (b', c', withWlHead hd s')))
    (b0 bFinal : β) (c0 cFinal : γ) (s0 sFinal : MonoState)
    (hRun : ForIn.forIn xs (b0, c0, s0) step = .ok (bFinal, cFinal, sFinal)) :
    WorklistStepInv s0 sFinal ∧
    ForIn.forIn xs (b0, c0, withWlHead hd s0) step = .ok (bFinal, cFinal, withWlHead hd sFinal) := by
  induction xs generalizing b0 c0 s0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRun ⊢
    rcases hRun with ⟨rfl, rfl, rfl⟩
    exact ⟨WorklistStepInv.refl _, rfl, rfl, rfl⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun ⊢
    obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hRun
    have hxs := hStep x (List.mem_cons_self ..) b0 c0 s0 stp hstp
    cases stp with
    | done p =>
      rcases p with ⟨b1, c1, s1⟩
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrest ⊢
      rcases hrest with ⟨rfl, rfl, rfl⟩
      exact ⟨hinv, rfl, rfl, rfl⟩
    | yield p =>
      rcases p with ⟨b1, c1, s1⟩
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind]
      rcases ih (fun a ha => hStep a (List.mem_cons_of_mem _ ha)) b1 c1 s1 hrest with ⟨hinv2, hw2⟩
      exact ⟨WorklistStepInv.trans hinv hinv2, hw2⟩

private theorem markGlobalUsed_worklist_step (st : MonoState) (gid : Nat) (hd : MonoKey × FnName) :
    WorklistStepInv st (markGlobalUsed st gid) ∧
    markGlobalUsed (withWlHead hd st) gid = withWlHead hd (markGlobalUsed st gid) := by
  unfold markGlobalUsed
  dsimp only
  split
  · exact ⟨WorklistStepInv.refl st, rfl⟩
  · exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩

private theorem internInst_worklist_step (st : MonoState) (key : MonoKey) (hd : MonoKey × FnName) :
    WorklistStepInv st (internInst st key).2 ∧
    internInst (withWlHead hd st) key = ((internInst st key).1, withWlHead hd (internInst st key).2) := by
  unfold internInst
  dsimp only
  cases hf1 : (st.assignedByFun.getD key.funId []).find? (fun p => p.1 == key) with
  | some p => exact ⟨WorklistStepInv.refl st, rfl⟩
  | none =>
    dsimp only
    cases hf2 : (if st.assignedByFun.isEmpty then st.assigned.find? (fun p => p.1 == key) else none) with
    | some p => exact ⟨WorklistStepInv.refl st, rfl⟩
    | none =>
      refine ⟨⟨fun _ h => List.mem_append.mpr (Or.inl h), fun p hp => ?_⟩, rfl⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
      · exact Or.inl hp

private theorem internStaticGlobalGetter?_worklist_step (gid : Nat) (ty : Ty) (st : MonoState)
    (hd : MonoKey × FnName) :
    WorklistStepInv st (internStaticGlobalGetter? gid ty st).2 ∧
    internStaticGlobalGetter? gid ty (withWlHead hd st) =
      ((internStaticGlobalGetter? gid ty st).1, withWlHead hd (internStaticGlobalGetter? gid ty st).2) := by
  unfold internStaticGlobalGetter?
  dsimp only
  split
  · exact ⟨WorklistStepInv.refl st, rfl⟩
  · refine ⟨⟨fun _ h => ?_, fun _ h => ?_⟩, ?_⟩
    · simp only [markGlobalUsed]; split <;> exact h
    · simp only [markGlobalUsed] at h ⊢; split at h <;> exact Or.inl h
    · simp only [markGlobalUsed]; split <;> rfl

private theorem internSuperVTableGetter?_worklist_step (superVtName : VTableName) (superTraitId : Nat)
    (st : MonoState) (hd : MonoKey × FnName) :
    WorklistStepInv st (internSuperVTableGetter? superVtName superTraitId st).2 ∧
    internSuperVTableGetter? superVtName superTraitId (withWlHead hd st) =
      ((internSuperVTableGetter? superVtName superTraitId st).1,
       withWlHead hd (internSuperVTableGetter? superVtName superTraitId st).2) := by
  unfold internSuperVTableGetter?
  dsimp only
  split
  · exact ⟨WorklistStepInv.refl st, rfl⟩
  · exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩

private theorem ensureStaticInitLock_worklist_step (st : MonoState) (hd : MonoKey × FnName) :
    WorklistStepInv st (ensureStaticInitLock st).2 ∧
    ensureStaticInitLock (withWlHead hd st) =
      ((ensureStaticInitLock st).1, withWlHead hd (ensureStaticInitLock st).2) := by
  unfold ensureStaticInitLock
  dsimp only
  split
  · exact ⟨WorklistStepInv.refl st, rfl⟩
  · exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩

private theorem except_bind_step_wl {s0 s1 s2 : MonoState} {α β : Type}
    {e : Except String α} {f : α → Except String β} {res : β} (a : α)
    (h : WorklistStepInv s0 s1 ∧ e = .ok a)
    (h12 : WorklistStepInv s1 s2) (hf : f a = .ok res) :
    WorklistStepInv s0 s2 ∧ (e >>= f) = .ok res := by
  refine ⟨WorklistStepInv.trans h.1 h12, ?_⟩
  rw [h.2]; exact hf

private theorem except_ite_throw_ok {α : Type} {P : Prop} [Decidable P] {err : String}
    {rest : Except String α} {a : α}
    (h : (if P then (Except.error err : Except String α) else rest) = .ok a) :
    ¬ P ∧ rest = .ok a := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

local macro "close_static_init_buf_wl" T:term "," bundle:term "," gid:term "," s0:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  conv => rhs; lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf ⊢
  cases hgf : ($bundle).globals.find? (·.id == $gid) <;>
    (rw [hgf] at hBuf; try (cases hBuf; done))
  dsimp only at hBuf ⊢
  cases hst : (‹PolyGlobalDecl›).isStatic <;>
    (simp only [hst, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hBuf ⊢;
     try (cases hBuf; done))
  cases htl : (‹PolyGlobalDecl›).isThreadLocal <;>
    (simp only [htl, Bool.false_eq_true, ↓reduceIte] at hBuf ⊢; try (cases hBuf; done))
  cases hif : (‹PolyGlobalDecl›).initFun? <;>
    (rw [hif] at hBuf; try (cases hBuf; done))
  dsimp only at hBuf ⊢
  obtain ⟨gTy, hgTy, hBuf⟩ := except_bind_ok hBuf
  rw [hgTy]; dsimp only at hBuf ⊢
  cases hlay : gTy.layout? $T <;> (rw [hlay] at hBuf; try (cases hBuf; done))
  cases (‹LayoutStrategy›) <;> try (dsimp only at hBuf ⊢; cases hBuf; done)
  dsimp only at hBuf ⊢
  obtain ⟨initPf, hpf, hBuf⟩ := except_bind_ok hBuf
  rw [hpf]; dsimp only at hBuf ⊢
  cases hargs : initPf.args.isEmpty <;>
    (simp only [hargs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hBuf ⊢;
     try (cases hBuf; done))
  obtain ⟨iTys, hi1, hBuf⟩ := except_bind_ok hBuf
  obtain ⟨iConsts, hi2, hBuf⟩ := except_bind_ok hBuf
  obtain ⟨iTrs, hi3, hBuf⟩ := except_bind_ok hBuf
  rw [hi1, hi2, hi3]; dsimp only at hBuf ⊢
  cases hirp : initPf.locals.find? (fun p => p.1 == initPf.ret) <;>
    (rw [hirp] at hBuf; try (cases hBuf; done))
  dsimp only at hBuf ⊢
  obtain ⟨initRetTy, hirt, hBuf⟩ := except_bind_ok hBuf
  rw [hirt]; dsimp only at hBuf ⊢
  cases hne : (initRetTy != gTy) <;>
    (simp only [hne, Bool.false_eq_true, ↓reduceIte] at hBuf ⊢; try (cases hBuf; done))
  cases hsd : ($s0).staticInitData.find? (fun p => p.1 == $gid) with
  | some p =>
    rw [hsd] at hBuf; cases hBuf
    exact ⟨WorklistStepInv.refl $s0, rfl⟩
  | none =>
    rw [hsd] at hBuf; cases hBuf
    exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩))

private theorem internInst_fst_wl_eq (sL sR : MonoState) (key : MonoKey) (hd : MonoKey × FnName)
    (hs : sL = withWlHead hd sR) :
    (internInst sL key).1 = (internInst sR key).1 := by
  rw [hs, (internInst_worklist_step sR key hd).2]

private theorem internInst_snd_wl_eq (sL sR : MonoState) (key : MonoKey) (hd : MonoKey × FnName)
    (hs : sL = withWlHead hd sR) :
    (internInst sL key).2 = withWlHead hd (internInst sR key).2 := by
  rw [hs, (internInst_worklist_step sR key hd).2]

private theorem wl_step_with_same_wl (s sR : MonoState) (key : MonoKey) (hd : MonoKey × FnName)
    (hw : sR.worklist = s.worklist) (ha : sR.assigned = s.assigned) :
    WorklistStepInv s (internInst sR key).2 :=
  WorklistStepInv.trans ⟨fun _ hp => hw ▸ hp, fun _ hp => Or.inl (ha ▸ hp)⟩
    (internInst_worklist_step sR key hd).1

local macro "close_static_init_entry_wl" T:term "," bundle:term "," gid:term "," s0:term "," hd:ident : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  conv => rhs; lhs; whnf
  try simp only [pure, Except.pure] at hEntry ⊢
  obtain ⟨resBuf, hBuf, hEntry⟩ := except_bind_ok hEntry
  have hEntry' := except_pure_ok_eq hEntry
  cases hEntry'
  conv at hBuf => lhs; whnf
  try simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  rw [and_comm]
  split <;> (
    rename_i hsplit
    conv at hsplit => lhs; whnf
    try simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at hsplit
    cases hgf : ($bundle).globals.find? (·.id == $gid) <;>
      (rw [hgf] at hBuf hsplit; try (cases hBuf; done))
    dsimp only at hBuf hsplit
    cases hst : (‹PolyGlobalDecl›).isStatic <;>
      (try simp only [hst, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hBuf hsplit;
       try (cases hBuf; done))
    cases htl : (‹PolyGlobalDecl›).isThreadLocal <;>
      (try simp only [htl, Bool.false_eq_true, ↓reduceIte] at hBuf hsplit; try (cases hBuf; done))
    cases hif : (‹PolyGlobalDecl›).initFun? <;>
      (rw [hif] at hBuf hsplit; try (cases hBuf; done))
    dsimp only at hBuf hsplit
    obtain ⟨gTy, hgTy, hBuf⟩ := except_bind_ok hBuf
    rw [hgTy] at hsplit; dsimp only at hBuf hsplit
    cases hlay : gTy.layout? $T <;> (rw [hlay] at hBuf hsplit; try (cases hBuf; done))
    cases (‹LayoutStrategy›) <;> try (dsimp only at hBuf hsplit; cases hBuf; done)
    dsimp only at hBuf hsplit
    obtain ⟨initPf, hpf, hBuf⟩ := except_bind_ok hBuf
    rw [hpf] at hsplit; dsimp only at hBuf hsplit
    cases hargs : initPf.args.isEmpty <;>
      (try simp only [hargs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hBuf hsplit;
       try (cases hBuf; done))
    obtain ⟨iTys, hi1, hBuf⟩ := except_bind_ok hBuf
    obtain ⟨iConsts, hi2, hBuf⟩ := except_bind_ok hBuf
    obtain ⟨iTrs, hi3, hBuf⟩ := except_bind_ok hBuf
    rw [hi1, hi2, hi3] at hsplit; dsimp only at hBuf hsplit
    cases hirp : initPf.locals.find? (fun p => p.1 == initPf.ret) <;>
      (rw [hirp] at hBuf hsplit; try (cases hBuf; done))
    dsimp only at hBuf hsplit
    obtain ⟨initRetTy, hirt, hBuf⟩ := except_bind_ok hBuf
    rw [hirt] at hsplit; dsimp only at hBuf hsplit
    cases hne : (initRetTy != gTy) <;>
      (try simp only [hne, Bool.false_eq_true, ↓reduceIte] at hBuf hsplit; try (cases hBuf; done))
    cases hsd : ($s0).staticInitData.find? (fun p => p.1 == $gid) with
    | some p =>
      rw [hsd] at hBuf hsplit; dsimp only at hBuf hsplit
      cases hBuf; cases hsplit <;> (
        refine ⟨?_, wl_step_with_same_wl $s0 _ _ $hd rfl rfl⟩
        dsimp only
        refine congrArg Except.ok ?_
        congr 1
        · congr 1; exact internInst_fst_wl_eq _ _ _ $hd rfl
        · exact internInst_snd_wl_eq _ _ _ $hd rfl)
    | none =>
      rw [hsd] at hBuf hsplit; dsimp only at hBuf hsplit
      cases hBuf; cases hsplit <;> (
        refine ⟨?_, wl_step_with_same_wl $s0 _ _ $hd rfl rfl⟩
        dsimp only
        refine congrArg Except.ok ?_
        congr 1
        · congr 1; exact internInst_fst_wl_eq _ _ _ $hd rfl
        · exact internInst_snd_wl_eq _ _ _ $hd rfl))))

private theorem internStaticInitAddr?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
    (gid : Nat) (inStaticInit : Bool) (st st' : MonoState) (fnName : FnName) (hd : MonoKey × FnName)
    (h : internStaticInitAddr? T bundle gid inStaticInit st = .ok (fnName, st')) :
    WorklistStepInv st st' ∧
    internStaticInitAddr? T bundle gid inStaticInit (withWlHead hd st) = .ok (fnName, withWlHead hd st') := by
  unfold internStaticInitAddr? at h ⊢
  cases hfind : st.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) with
  | some p =>
    rw [hfind] at h; dsimp only at h ⊢
    have h' := except_pure_ok_eq h; cases h'
    exact ⟨WorklistStepInv.refl st, rfl⟩
  | none =>
    rw [hfind] at h; dsimp only at h ⊢
    by_cases hIn : inStaticInit = true
    · subst hIn
      simp (config := { zeta := false }) only [↓reduceIte, pure, Except.pure] at h ⊢
      obtain ⟨resBuf, hBuf, hfin⟩ := except_bind_ok h
      have hfin' := except_pure_ok_eq hfin; cases hfin'
      apply except_bind_step_wl (s1 := resBuf.2.2.2.2.2.2)
        (resBuf.1, resBuf.2.1, resBuf.2.2.1, resBuf.2.2.2.1,
          resBuf.2.2.2.2.1, resBuf.2.2.2.2.2.1, withWlHead hd resBuf.2.2.2.2.2.2)
      · revert hBuf; close_static_init_buf_wl T, bundle, gid, st
      · exact ⟨fun _ h => h, fun _ h => Or.inl h⟩
      · rfl
    · have hInF : inStaticInit = false := by cases inStaticInit <;> simp_all
      subst hInF
      simp (config := { zeta := false }) only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
      obtain ⟨graph, hgr, h⟩ := except_bind_ok h
      obtain ⟨orderedGids, hord, h⟩ := except_bind_ok h
      obtain ⟨resEntries, hforEntries, h⟩ := except_bind_ok h
      rw [hgr]; dsimp only at h ⊢
      rw [hord]; dsimp only at h ⊢
      have hlock := ensureStaticInitLock_worklist_step st hd
      have hEntries := list_forIn_worklist_step orderedGids.zipIdx _ hd
        (fun x _ s b stp hstp => by
          dsimp only at hstp ⊢
          obtain ⟨⟨e, curSt'⟩, hEntry, hs⟩ := except_bind_ok hstp
          have hs' := except_pure_ok_eq hs; cases hs'
          dsimp only
          apply except_bind_step_wl (s1 := curSt') (e, withWlHead hd curSt')
          · revert hEntry; close_static_init_entry_wl T, bundle, x.1, s, hd
          · exact WorklistStepInv.refl curSt'
          · rfl)
        (ensureStaticInitLock st).2 resEntries.1 [] resEntries.2 hforEntries
      rw [congrArg Prod.fst hlock.2, congrArg Prod.snd hlock.2]
      erw [hEntries.2]
      dsimp only at h ⊢
      split at h
      · have h' := except_pure_ok_eq h; cases h'
        exact ⟨WorklistStepInv.trans hlock.1 (WorklistStepInv.trans hEntries.1
          ⟨fun _ h => h, fun _ h => Or.inl h⟩), rfl⟩
      · cases h

private theorem internDropShimForDestruct?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (destructRef : ResolvedTraitRef)
    (st st' : MonoState) (fnName : FnName) (hd : MonoKey × FnName)
    (h : internDropShimForDestruct? T bundle traitId rSelf destructRef st = .ok (fnName, st')) :
    WorklistStepInv st st' ∧
    internDropShimForDestruct? T bundle traitId rSelf destructRef (withWlHead hd st) =
      .ok (fnName, withWlHead hd st') := by
  unfold internDropShimForDestruct? at h ⊢
  dsimp only at h ⊢
  cases hfind : st.dropShims.find? (fun p => p.1.1 == traitId && p.1.2.1 == rSelf.ty && p.1.2.2.beqExact destructRef) with
  | some p =>
    rw [hfind] at h; cases h
    exact ⟨WorklistStepInv.refl st, rfl⟩
  | none =>
    rw [hfind] at h; dsimp only at h ⊢
    cases destructRef with
    | NoopDestruct =>
      cases h
      exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩
    | Impl destructImplId dTys dConsts dTrs =>
      dsimp only at h ⊢
      obtain ⟨destructImpl, hti, h⟩ := except_bind_ok h
      rw [hti]; simp only [bind, Except.bind] at h ⊢
      cases hmf : destructImpl.methods.find? (fun p => p.1 == 0) with
      | none => rw [hmf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      | some p0 =>
        rw [hmf] at h; dsimp only at h ⊢
        obtain ⟨fTys, hf1, h⟩ := except_bind_ok h
        obtain ⟨fConsts, hf2, h⟩ := except_bind_ok h
        obtain ⟨⟨fTrs, fTrParents⟩, hf3, h⟩ := except_bind_ok h
        rw [hf1, hf2, hf3]; dsimp only at h ⊢
        have h' := except_pure_ok_eq h; cases h'
        let key : MonoKey := {
          funId := p0.2.funId,
          env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs, traitArgParents := fTrParents }
        }
        have hint := internInst_worklist_step st key hd
        refine ⟨WorklistStepInv.trans hint.1 ⟨fun _ h => h, fun _ h => Or.inl h⟩, ?_⟩
        rw [show (internInst (withWlHead hd st) key).1 = (internInst st key).1 by rw [hint.2]]
        rw [show (internInst (withWlHead hd st) key).2 = withWlHead hd (internInst st key).2 by rw [hint.2]]
        rfl
    | UnknownDestruct | UnsupportedDynAssocBound _ | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ =>
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h

local macro "close_vtable_shim_tail" hi:term : tactic => `(tactic| (
  intro h2
  dsimp only [pure, Except.pure] at h2 ⊢
  split at h2
  · cases h2; exact ⟨($hi).1, rfl⟩
  · split at h2
    · cases h2
    · try dsimp only at h2 ⊢
      cases h2
      exact ⟨WorklistStepInv.trans ($hi).1 ⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩))

private theorem internVTableMethodShim?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
    (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv) (methodFun : PolyFunRef)
    (st st' : MonoState) (fnName : FnName) (hd : MonoKey × FnName)
    (h : internVTableMethodShim? T bundle td methodId vtEnv methodFun st = .ok (fnName, st')) :
    WorklistStepInv st st' ∧
    internVTableMethodShim? T bundle td methodId vtEnv methodFun (withWlHead hd st) =
      .ok (fnName, withWlHead hd st') := by
  unfold internVTableMethodShim? at h ⊢
  cases hms : td.methodSigs[methodId]? with
  | none => rw [hms] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some optSig =>
    cases optSig with
    | none => rw [hms] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | some msig =>
      rw [hms] at h; dsimp only at h ⊢
      obtain ⟨rc, hrc, h⟩ := except_bind_ok h
      rw [hrc]; simp only [bind, Except.bind] at h ⊢
      cases rc with
      | mono concreteKey =>
        dsimp only at h ⊢
        have hi := internInst_worklist_step st concreteKey hd
        rw [show (internInst (withWlHead hd st) concreteKey).1 = (internInst st concreteKey).1 by rw [hi.2]]
        rw [show (internInst (withWlHead hd st) concreteKey).2 = withWlHead hd (internInst st concreteKey).2 by rw [hi.2]]
        generalize heq_inst : internInst st concreteKey = pInst at h hi
        rcases pInst with ⟨concreteFn, st1⟩
        dsimp only at h hi ⊢
        obtain ⟨pf, hpf, h⟩ := except_bind_ok h
        obtain ⟨concreteArgTys, hca, h⟩ := except_bind_ok h
        obtain ⟨retLidTy, hrl, h⟩ := except_bind_ok h
        obtain ⟨concreteRetTy, hcr, h⟩ := except_bind_ok h
        rw [hpf]; dsimp only at h ⊢
        rw [hca]; dsimp only at h ⊢
        rw [hrl]; dsimp only at h ⊢
        rw [hcr]; dsimp only at h ⊢
        cases hlen : (msig.inputs.length != concreteArgTys.length) <;>
          (simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢; try (cases h; done))
        cases hm0 : msig.inputs[0]? with
        | none => rw [hm0] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        | some msigRecvId =>
          rw [hm0] at h; dsimp only at h ⊢
          cases hc0 : concreteArgTys[0]? with
          | none => rw [hc0] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
          | some concreteRecvTy =>
            rw [hc0] at h; dsimp only at h ⊢
            obtain ⟨msigRecvDef, hgp, h⟩ := except_bind_ok h
            rw [hgp]; dsimp only at h ⊢
            cases msigRecvDef with
            | Ref rk selfId =>
              dsimp only at h ⊢
              have h1 := except_ite_throw_ok h
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1.1)]
              have h2 := h1.2
              cases concreteRecvTy with
              | Ptr pt =>
                cases pt with
                | Ref rk' pi =>
                  try dsimp only at h2 ⊢
                  by_cases hbad : (rk' != rk || pi.layout.metaKind != PointerMetaKind.None) = true
                  · simp only [hbad, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
                  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                    revert h2; close_vtable_shim_tail hi
                | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
              | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
            | Box selfId _ =>
              dsimp only at h ⊢
              have h1 := except_ite_throw_ok h
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1.1)]
              have h2 := h1.2
              cases concreteRecvTy with
              | Ptr pt =>
                cases pt with
                | Box pi =>
                  try dsimp only at h2 ⊢
                  by_cases hbad : (pi.layout.metaKind != PointerMetaKind.None) = true
                  · simp only [hbad, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
                  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                    revert h2; close_vtable_shim_tail hi
                | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
              | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
            | RawPtr selfId =>
              dsimp only at h ⊢
              have h1 := except_ite_throw_ok h
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1.1)]
              have h2 := h1.2
              cases concreteRecvTy with
              | Ptr pt =>
                cases pt with
                | Raw mk =>
                  cases mk with
                  | None => revert h2; close_vtable_shim_tail hi
                  | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
                | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
              | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h2; cases h2
            | TypeVar a b =>
              cases a <;> cases b <;> try dsimp only at h ⊢
              · have h1 := except_ite_throw_ok h
                rw [ite_eq_right_of_eq_false _ _ (eq_false h1.1)]
                have h2 := h1.2
                revert h2; close_vtable_shim_tail hi
              all_goals (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
            | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h

local macro "close_dyn_trampoline_tail_wl" vtableTraitId:ident "," tid:ident "," slotIdx:ident ","
    superSlotPath:ident "," upcastLeaf:ident "," st:ident "," h:ident : tactic => `(tactic| (
  revert $h
  intro ht
  cases hfind : ($st).dynTrampolines.find? (fun p => p.1 == ($vtableTraitId, $tid, $slotIdx, $superSlotPath, _, _)) with
  | some p =>
    rw [hfind] at ht; dsimp only at ht ⊢
    have h' := except_pure_ok_eq ht; cases h'
    exact ⟨WorklistStepInv.refl $st, rfl⟩
  | none =>
    rw [hfind] at ht; dsimp only at ht ⊢
    obtain ⟨ca, hca, h2⟩ := except_bind_ok ht
    rw [hca]; dsimp only at h2 ⊢
    obtain ⟨vt, hvt, h3⟩ := except_bind_ok h2
    rw [hvt]; dsimp only at h3 ⊢
    cases hemp : ($superSlotPath).isEmpty
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
      cases hup : $upcastLeaf _ with
      | none => rw [hup] at h3; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h3; cases h3
      | some upcastLeafTy =>
        rw [hup] at h3; dsimp only at h3 ⊢
        cases upcastLeafTy with
        | Ptr upt =>
          dsimp only at h3 ⊢
          split at h3
          · cases h3
          · have h' := except_pure_ok_eq h3; cases h'
            exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩
        | PatternedPrim inner pat =>
          cases inner with
          | Ptr upt =>
            dsimp only at h3 ⊢
            split at h3
            · cases h3
            · have h' := except_pure_ok_eq h3; cases h'
              exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩
          | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h3; cases h3
        | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h3; cases h3
    · simp only [hemp, ↓reduceIte] at h3 ⊢
      have h' := except_pure_ok_eq h3; cases h'
      exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩))

private theorem dynTrampoline_tail_wl (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (td : PolyTraitDecl) (vtableTraitId slotIdx : Nat) (superSlotPath : List (Nat × Nat))
    (findLeaf : PointerMetaKind → Ty → Option (List Nat × Ty))
    (upcastLeaf : Ty → Option Ty)
    (rebuildSmartPtr : Ty → List Nat → ValueExpr → Ty → Except String (ValueExpr × Ty))
    (st st' : MonoState) (fnName : FnName) (byValRawRecvTy? : Option PtrType) (hd : MonoKey × FnName)
    (h : (do
      let some (some msig) := td.methodSigs[methodId]?
        | throw s!"TraitDecl `{td.name}` (#{tid}) missing signature for method {methodId}"
      let dynSelfTys ←
        if dynTys.isEmpty then
          let tn : TraitName := ⟨mkName tid⟩
          pure [{
            ty := .TraitObject tn
            pointee := {
              layout := .TraitObject tn
              inhabited := true
              unsafe_cells := .TraitObject
              freeze := td.impliedFreeze
              unpin := td.impliedUnpin
            }
          }]
        else
          pure dynTys
      let dynSelfTr : ResolvedTraitRef :=
        .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
      let dynEnv : MonoEnv := {
        tyArgs := dynSelfTys ++ mCallTys
        constArgs := dynConsts ++ mCallConsts
        traitArgs := mCallTrs
        selfTraitRef? := some dynSelfTr
      }
      let argTys ← msig.inputs.mapM (resolvePolyTy? T bundle dynEnv)
      let retTy ← resolvePolyTy? T bundle dynEnv msig.output
      let some rawRecvTy := argTys[0]?
        | throw s!"dyn dispatch on `{td.name}` method {methodId} has no receiver argument"
      let expectedMk := PointerMetaKind.VTablePointer ⟨mkName vtableTraitId⟩
      let (byValRawRecvTy?, effArgTys, recvTy, leafPath, leafTy) ←
        match rawRecvTy with
        | .TraitObject _ =>
          let rawPt : PtrType := .Raw expectedMk
          let ptrRecvTy : Ty := .Ptr rawPt
          pure (some rawPt, ptrRecvTy :: argTys.drop 1, ptrRecvTy, ([] : List Nat), ptrRecvTy)
        | _ =>
          let some (lp, lt) := findLeaf expectedMk rawRecvTy
            | throw s!"dyn dispatch receiver on `{td.name}` method {methodId} does not contain a unique wide pointer with metadata {repr expectedMk}: {repr rawRecvTy}"
          pure (none, argTys, rawRecvTy, lp, lt)
      let cacheKey := (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy)
      match st.dynTrampolines.find? (fun p => p.1 == cacheKey) with
      | some (_, nm) => return (nm, byValRawRecvTy?, st)
      | none =>
        let fnName : FnName := ⟨mkName st.nextFnId⟩
        let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
        localsMap := (localsMap.insert ⟨mkName 0⟩ retTy).2
        let mut argLocs : List LocalName := []
        for (aty, idx) in effArgTys.zipIdx do
          let loc : LocalName := ⟨mkName (idx + 1)⟩
          localsMap := (localsMap.insert loc aty).2
          argLocs := argLocs ++ [loc]
        let leafPlace : PlaceExpr :=
          leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (PlaceExpr.Local ⟨mkName 1⟩)
        let leafLoad : ValueExpr := .Load leafPlace
        let leafPtrVal : ValueExpr := match leafTy with
          | .Ptr _ => leafLoad
          | .PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) leafLoad
          | _ => leafLoad
        let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
        let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
        let mut curVtExpr := recvMeta
        let mut vtTempLocs : List LocalName := []
        for ((stepSlot, nextTraitId), i) in superSlotPath.zipIdx do
          let vtLoc : LocalName := ⟨mkName (effArgTys.length + 1 + i)⟩
          let vtLocTy : Ty := .Ptr (.VTablePtr ⟨mkName nextTraitId⟩)
          localsMap := (localsMap.insert vtLoc vtLocTy).2
          vtTempLocs := vtTempLocs ++ [vtLoc]
          let stepStmts : List Statement :=
            (if i == 0 then argLocs.map fun l => .Validate (.Local l) true else []) ++
            [.StorageLive vtLoc]
          let stepBb : BasicBlock := {
            statements := stepStmts
            terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName stepSlot⟩) curVtExpr) .Rust []
              (.Local vtLoc) (some ⟨mkName (i + 1)⟩) none
            kind := .Regular
          }
          blocksMap := (blocksMap.insert ⟨mkName i⟩ stepBb).2
          curVtExpr := .Load (.Local vtLoc)
        let callArgs ←
          if superSlotPath.isEmpty then
            pure (argLocs.map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
          else
            let some upcastLeafTy := upcastLeaf leafTy
              | throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: cannot upcast receiver leaf {repr leafTy}"
            let upcastLeafExpr : ValueExpr ← match upcastLeafTy with
              | .Ptr upt =>
                pure (.BinOp (.ConstructWidePointer upt) (.UnOp .GetThinPointer leafPtrVal) curVtExpr)
              | .PatternedPrim (.Ptr upt) _ =>
                pure (.UnOp (.Cast (.Transmute upcastLeafTy))
                  (.BinOp (.ConstructWidePointer (.Raw upt.metaKind)) (.UnOp .GetThinPointer leafPtrVal) curVtExpr))
              | _ =>
                throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: unexpected upcast leaf {repr upcastLeafTy}"
            let (upcastRecvExpr, _) ←
              rebuildSmartPtr recvTy leafPath upcastLeafExpr upcastLeafTy
            pure (ArgumentExpr.ByValue upcastRecvExpr ::
              (argLocs.drop 1).map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
        let callBbIdx := superSlotPath.length
        let retBbIdx := callBbIdx + 1
        let fnPtrExpr := ValueExpr.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) curVtExpr
        let callBb : BasicBlock := {
          statements := if superSlotPath.isEmpty then argLocs.map fun l => .Validate (.Local l) true else []
          terminator := .Call fnPtrExpr msig.abi callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName retBbIdx⟩) none
          kind := .Regular
        }
        let retBb : BasicBlock := {
          statements := vtTempLocs.map fun l => .StorageDead l
          terminator := .Return
          kind := .Regular
        }
        blocksMap := ((blocksMap.insert ⟨mkName callBbIdx⟩ callBb).2.insert ⟨mkName retBbIdx⟩ retBb).2
        let fn : Function := {
          locals := localsMap
          args := argLocs
          ret := ⟨mkName 0⟩
          calling_convention := msig.abi
          blocks := blocksMap
          start := ⟨mkName 0⟩
          implicit_writes := false
        }
        return (fnName, byValRawRecvTy?, { st with
          functions := (st.functions.insert fnName fn).2
          nextFnId := st.nextFnId + 1
          dynTrampolines := (cacheKey, fnName) :: st.dynTrampolines
        }) : Except String (FnName × Option PtrType × MonoState)) = .ok (fnName, byValRawRecvTy?, st')) :
    WorklistStepInv st st' ∧
    (do
      let st0 := withWlHead hd st
      let some (some msig) := td.methodSigs[methodId]?
        | throw s!"TraitDecl `{td.name}` (#{tid}) missing signature for method {methodId}"
      let dynSelfTys ←
        if dynTys.isEmpty then
          let tn : TraitName := ⟨mkName tid⟩
          pure [{
            ty := .TraitObject tn
            pointee := {
              layout := .TraitObject tn
              inhabited := true
              unsafe_cells := .TraitObject
              freeze := td.impliedFreeze
              unpin := td.impliedUnpin
            }
          }]
        else
          pure dynTys
      let dynSelfTr : ResolvedTraitRef :=
        .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
      let dynEnv : MonoEnv := {
        tyArgs := dynSelfTys ++ mCallTys
        constArgs := dynConsts ++ mCallConsts
        traitArgs := mCallTrs
        selfTraitRef? := some dynSelfTr
      }
      let argTys ← msig.inputs.mapM (resolvePolyTy? T bundle dynEnv)
      let retTy ← resolvePolyTy? T bundle dynEnv msig.output
      let some rawRecvTy := argTys[0]?
        | throw s!"dyn dispatch on `{td.name}` method {methodId} has no receiver argument"
      let expectedMk := PointerMetaKind.VTablePointer ⟨mkName vtableTraitId⟩
      let (byValRawRecvTy?, effArgTys, recvTy, leafPath, leafTy) ←
        match rawRecvTy with
        | .TraitObject _ =>
          let rawPt : PtrType := .Raw expectedMk
          let ptrRecvTy : Ty := .Ptr rawPt
          pure (some rawPt, ptrRecvTy :: argTys.drop 1, ptrRecvTy, ([] : List Nat), ptrRecvTy)
        | _ =>
          let some (lp, lt) := findLeaf expectedMk rawRecvTy
            | throw s!"dyn dispatch receiver on `{td.name}` method {methodId} does not contain a unique wide pointer with metadata {repr expectedMk}: {repr rawRecvTy}"
          pure (none, argTys, rawRecvTy, lp, lt)
      let cacheKey := (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy)
      match st0.dynTrampolines.find? (fun p => p.1 == cacheKey) with
      | some (_, nm) => return (nm, byValRawRecvTy?, st0)
      | none =>
        let fnName : FnName := ⟨mkName st0.nextFnId⟩
        let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
        localsMap := (localsMap.insert ⟨mkName 0⟩ retTy).2
        let mut argLocs : List LocalName := []
        for (aty, idx) in effArgTys.zipIdx do
          let loc : LocalName := ⟨mkName (idx + 1)⟩
          localsMap := (localsMap.insert loc aty).2
          argLocs := argLocs ++ [loc]
        let leafPlace : PlaceExpr :=
          leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (PlaceExpr.Local ⟨mkName 1⟩)
        let leafLoad : ValueExpr := .Load leafPlace
        let leafPtrVal : ValueExpr := match leafTy with
          | .Ptr _ => leafLoad
          | .PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) leafLoad
          | _ => leafLoad
        let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
        let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
        let mut curVtExpr := recvMeta
        let mut vtTempLocs : List LocalName := []
        for ((stepSlot, nextTraitId), i) in superSlotPath.zipIdx do
          let vtLoc : LocalName := ⟨mkName (effArgTys.length + 1 + i)⟩
          let vtLocTy : Ty := .Ptr (.VTablePtr ⟨mkName nextTraitId⟩)
          localsMap := (localsMap.insert vtLoc vtLocTy).2
          vtTempLocs := vtTempLocs ++ [vtLoc]
          let stepStmts : List Statement :=
            (if i == 0 then argLocs.map fun l => .Validate (.Local l) true else []) ++
            [.StorageLive vtLoc]
          let stepBb : BasicBlock := {
            statements := stepStmts
            terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName stepSlot⟩) curVtExpr) .Rust []
              (.Local vtLoc) (some ⟨mkName (i + 1)⟩) none
            kind := .Regular
          }
          blocksMap := (blocksMap.insert ⟨mkName i⟩ stepBb).2
          curVtExpr := .Load (.Local vtLoc)
        let callArgs ←
          if superSlotPath.isEmpty then
            pure (argLocs.map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
          else
            let some upcastLeafTy := upcastLeaf leafTy
              | throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: cannot upcast receiver leaf {repr leafTy}"
            let upcastLeafExpr : ValueExpr ← match upcastLeafTy with
              | .Ptr upt =>
                pure (.BinOp (.ConstructWidePointer upt) (.UnOp .GetThinPointer leafPtrVal) curVtExpr)
              | .PatternedPrim (.Ptr upt) _ =>
                pure (.UnOp (.Cast (.Transmute upcastLeafTy))
                  (.BinOp (.ConstructWidePointer (.Raw upt.metaKind)) (.UnOp .GetThinPointer leafPtrVal) curVtExpr))
              | _ =>
                throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: unexpected upcast leaf {repr upcastLeafTy}"
            let (upcastRecvExpr, _) ←
              rebuildSmartPtr recvTy leafPath upcastLeafExpr upcastLeafTy
            pure (ArgumentExpr.ByValue upcastRecvExpr ::
              (argLocs.drop 1).map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
        let callBbIdx := superSlotPath.length
        let retBbIdx := callBbIdx + 1
        let fnPtrExpr := ValueExpr.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) curVtExpr
        let callBb : BasicBlock := {
          statements := if superSlotPath.isEmpty then argLocs.map fun l => .Validate (.Local l) true else []
          terminator := .Call fnPtrExpr msig.abi callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName retBbIdx⟩) none
          kind := .Regular
        }
        let retBb : BasicBlock := {
          statements := vtTempLocs.map fun l => .StorageDead l
          terminator := .Return
          kind := .Regular
        }
        blocksMap := ((blocksMap.insert ⟨mkName callBbIdx⟩ callBb).2.insert ⟨mkName retBbIdx⟩ retBb).2
        let fn : Function := {
          locals := localsMap
          args := argLocs
          ret := ⟨mkName 0⟩
          calling_convention := msig.abi
          blocks := blocksMap
          start := ⟨mkName 0⟩
          implicit_writes := false
        }
        return (fnName, byValRawRecvTy?, { st0 with
          functions := (st0.functions.insert fnName fn).2
          nextFnId := st0.nextFnId + 1
          dynTrampolines := (cacheKey, fnName) :: st0.dynTrampolines
        }) : Except String (FnName × Option PtrType × MonoState)) = .ok (fnName, byValRawRecvTy?, withWlHead hd st') := by
  dsimp only at h ⊢
  cases hms : td.methodSigs[methodId]? with
  | none => rw [hms] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some optSig =>
    cases optSig with
    | none => rw [hms] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | some msig =>
      rw [hms] at h; dsimp only at h ⊢
      cases hde : dynTys.isEmpty <;>
        (simp only [hde, Bool.false_eq_true, ↓reduceIte] at h ⊢;
         dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢)
      all_goals (
        obtain ⟨argTys, ha, h⟩ := except_bind_ok h
        obtain ⟨retTy, hr, h⟩ := except_bind_ok h
        rw [ha, hr]; dsimp only at h ⊢
        cases h0 : argTys[0]? with
        | none => rw [h0] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        | some rawRecvTy =>
          rw [h0] at h; dsimp only at h ⊢
          cases rawRecvTy with
          | TraitObject _ =>
            dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢
            close_dyn_trampoline_tail_wl vtableTraitId, tid, slotIdx, superSlotPath, upcastLeaf, st, h
          | _ =>
            all_goals (
              dsimp only at h ⊢
              cases hleaf : findLeaf (PointerMetaKind.VTablePointer ⟨mkName vtableTraitId⟩) _ with
              | none => rw [hleaf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
              | some leaf =>
                rw [hleaf] at h; dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢
                close_dyn_trampoline_tail_wl vtableTraitId, tid, slotIdx, superSlotPath, upcastLeaf, st, h))

private theorem internDynDispatchTrampoline?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey) := [])
    (dynAssocValKeys : List NominalTyKey := [])
    (dynNonSelfArgKey? : Option DynTraitArgKey := none)
    (st st' : MonoState) (fnName : FnName) (byValRawRecvTy? : Option PtrType) (hd : MonoKey × FnName)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st =
      .ok (fnName, byValRawRecvTy?, st')) :
    WorklistStepInv st st' ∧
    internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? (withWlHead hd st) =
      .ok (fnName, byValRawRecvTy?, withWlHead hd st') := by
  unfold internDynDispatchTrampoline? at h ⊢
  dsimp only at h ⊢
  obtain ⟨td, htd, h1⟩ := except_bind_ok h
  rw [htd]; simp only [bind, Except.bind] at h1 ⊢
  clear h
  cases hcond : (td.langItem == some "Destruct" && methodId == 0)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hvm : td.vtableMethodMap.find? (fun p => p.1 == methodId)
    · rw [hvm] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
    · rw [hvm] at h1; try dsimp only at h1 ⊢
      rename_i vmPair
      cases hd0 : dynTys[0]?
      · rw [hd0] at h1; try dsimp only [bind, Except.bind, pure, Except.pure] at h1 ⊢
        exact dynTrampoline_tail_wl T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
          td tid _ [] findMonoDynLeafPath? (upcastLeafDynTy? ⟨mkName tid⟩)
          (rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩)) st st' fnName byValRawRecvTy? hd h1
      · rw [hd0] at h1; try dsimp only at h1 ⊢
        rename_i dyn0
        cases hlay : dyn0.pointee.layout
        case TraitObject tn =>
          rw [hlay] at h1; try dsimp only at h1 ⊢
          cases heqt : (tn == ⟨mkName tid⟩ && dynSuperPath.isEmpty)
          · simp only [heqt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            cases hvtd : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn)
            · rw [hvtd] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
            · rw [hvtd] at h1; try dsimp only at h1 ⊢
              rename_i vtd
              cases hsp : (if !dynSuperPath.isEmpty then resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid else findSuperTraitSlotPath? bundle vtd.id tid)
              · rw [hsp] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
              · rw [hsp] at h1; dsimp only at h1 ⊢
                rename_i spath
                exact dynTrampoline_tail_wl T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
                  dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
                  td vtd.id vmPair.2 spath findMonoDynLeafPath? (upcastLeafDynTy? ⟨mkName tid⟩)
                  (rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩)) st st' fnName byValRawRecvTy? hd h1
          · simp only [heqt, ↓reduceIte, pure, Except.pure] at h1 ⊢
            exact dynTrampoline_tail_wl T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
              dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
              td tid _ [] findMonoDynLeafPath? (upcastLeafDynTy? ⟨mkName tid⟩)
              (rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩)) st st' fnName byValRawRecvTy? hd h1
        all_goals (
          (try rw [hlay] at h1)
          try dsimp only [bind, Except.bind, pure, Except.pure] at h1 ⊢
          exact dynTrampoline_tail_wl T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
            dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
            td tid _ [] findMonoDynLeafPath? (upcastLeafDynTy? ⟨mkName tid⟩)
            (rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩)) st st' fnName byValRawRecvTy? hd h1)
  · simp only [hcond, ↓reduceIte] at h1 ⊢
    cases hd0 : dynTys[0]?
    · rw [hd0] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
    · rw [hd0] at h1; try dsimp only at h1 ⊢
      rename_i dyn0
      cases hlay : dyn0.pointee.layout
      case TraitObject tn =>
        rw [hlay] at h1; try dsimp only at h1 ⊢
        cases hvtd : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn)
        · rw [hvtd] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
        · rw [hvtd] at h1; try dsimp only at h1 ⊢
          rename_i vtd
          cases hds : vtd.dropSlot?
          · rw [hds] at h1; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
          · rw [hds] at h1; try dsimp only at h1 ⊢
            rename_i dSlot
            cases hsl : vtd.vtableMethodSlots
            · rw [hsl] at h1; try dsimp only at h1 ⊢
              cases hcon : !(List.range vtd.methods.length).contains dSlot
              · simp only [hcon, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h1 ⊢
                exact dynTrampoline_tail_wl T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
                  dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
                  td vtd.id dSlot [] findMonoDynLeafPath? (upcastLeafDynTy? ⟨mkName tid⟩)
                  (rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩)) st st' fnName byValRawRecvTy? hd h1
              · simp only [hcon, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
            · rw [hsl] at h1; try dsimp only at h1 ⊢
              rename_i slots
              cases hcon : !(slots.contains dSlot)
              · simp only [hcon, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h1 ⊢
                exact dynTrampoline_tail_wl T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
                  dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
                  td vtd.id dSlot [] findMonoDynLeafPath? (upcastLeafDynTy? ⟨mkName tid⟩)
                  (rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩)) st st' fnName byValRawRecvTy? hd h1
              · simp only [hcon, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1
      all_goals ((try rw [hlay] at h1); simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1; cases h1)

private theorem internBuiltinCopyClone?_worklist_step (isCloneFrom : Bool) (rSelf : ResolvedTy)
    (st : MonoState) (hd : MonoKey × FnName) :
    WorklistStepInv st (internBuiltinCopyClone? isCloneFrom rSelf st).2 ∧
    internBuiltinCopyClone? isCloneFrom rSelf (withWlHead hd st) =
      ((internBuiltinCopyClone? isCloneFrom rSelf st).1,
       withWlHead hd (internBuiltinCopyClone? isCloneFrom rSelf st).2) := by
  unfold internBuiltinCopyClone?
  dsimp only
  cases hfind : st.builtinCopyClones.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf) with
  | some p =>
    dsimp only
    exact ⟨WorklistStepInv.refl st, rfl⟩
  | none =>
    dsimp only
    refine ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, ?_⟩
    cases isCloneFrom <;> rfl

private theorem resolveCallee?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (st st' : MonoState) (fnName : FnName) (hd : MonoKey × FnName)
    (h : resolveCallee? T bundle env callee st = .ok (fnName, st')) :
    WorklistStepInv st st' ∧
    resolveCallee? T bundle env callee (withWlHead hd st) = .ok (fnName, withWlHead hd st') := by
  unfold resolveCallee? at h ⊢
  obtain ⟨rc, hrc, h⟩ := except_bind_ok h
  rw [hrc]; simp only [bind, Except.bind] at h ⊢
  cases rc with
  | noopDestruct =>
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | mono key =>
    have h' := except_pure_ok_eq h
    have hi := internInst_worklist_step st key hd
    have hfn : (internInst st key).1 = fnName := congrArg Prod.fst h'
    have hst : (internInst st key).2 = st' := congrArg Prod.snd h'
    rw [← hfn, ← hst]
    refine ⟨hi.1, ?_⟩
    simp only [pure, Except.pure, hi.2]
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    dsimp only at h ⊢
    obtain ⟨⟨fnName', byValRawRecvTy?, st1⟩, hdyn, h⟩ := except_bind_ok h
    have hdW := internDynDispatchTrampoline?_worklist_step T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st1 fnName' byValRawRecvTy? hd hdyn
    cases hsome : byValRawRecvTy?.isSome
    · simp only [hsome, Bool.false_eq_true, ↓reduceIte] at h
      have h' := except_pure_ok_eq h; cases h'
      refine ⟨hdW.1, ?_⟩
      rw [hdW.2]
      simp only [hsome, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    · simp only [hsome, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      cases h
  | builtinCopyClone isCloneFrom rSelf =>
    have h' := except_pure_ok_eq h
    have hi := internBuiltinCopyClone?_worklist_step isCloneFrom rSelf st hd
    have hfn : (internBuiltinCopyClone? isCloneFrom rSelf st).1 = fnName := congrArg Prod.fst h'
    have hst : (internBuiltinCopyClone? isCloneFrom rSelf st).2 = st' := congrArg Prod.snd h'
    rw [← hfn, ← hst]
    refine ⟨hi.1, ?_⟩
    simp only [pure, Except.pure, hi.2]
  | staticGlobalGetter gid gTy =>
    have h' := except_pure_ok_eq h
    have hi := internStaticGlobalGetter?_worklist_step gid gTy st hd
    have hfn : (internStaticGlobalGetter? gid gTy st).1 = fnName := congrArg Prod.fst h'
    have hst : (internStaticGlobalGetter? gid gTy st).2 = st' := congrArg Prod.snd h'
    rw [← hfn, ← hst]
    refine ⟨hi.1, ?_⟩
    simp only [pure, Except.pure, hi.2]
  | staticInitAddr gid =>
    exact internStaticInitAddr?_worklist_step T bundle gid false st st' fnName hd h

private theorem internBuiltinSizedVTable?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (st st' : MonoState) (vtName : VTableName) (hd : MonoKey × FnName)
    (h : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st = .ok (vtName, st')) :
    WorklistStepInv st st' ∧
    internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? (withWlHead hd st) =
      .ok (vtName, withWlHead hd st') := by
  unfold internBuiltinSizedVTable? at h ⊢
  dsimp only at h ⊢
  dsimp only [withWlHead]
  split at h
  · have h' := except_pure_ok_eq h; cases h'
    exact ⟨WorklistStepInv.refl st, rfl⟩
  · try dsimp only at h ⊢
    cases hlay : rSelf.pointee.layout
    all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
    rw [hlay] at h; dsimp only at h ⊢
    cases hcell : rSelf.pointee.unsafe_cells
    all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
    rw [hcell] at h; dsimp only at h ⊢
    obtain ⟨td, htd, h⟩ := except_bind_ok h
    rw [htd]; simp only [bind, Except.bind] at h ⊢
    obtain ⟨loopRes, hfor, hret⟩ := except_bind_ok h
    have hret' := except_pure_ok_eq hret; cases hret'
    let curSt : MonoState := {
      st with
        builtinSizedVTables := ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st.nextVTableId⟩) :: st.builtinSizedVTables
        nextVTableId := st.nextVTableId + 1
    }
    have hloop := list_forIn_worklist_step
      (td.vtableMethodSlots.getD (List.range td.methods.length)) _ hd
      (fun slotIdx _ s b stp hstp => by
        dsimp only at hstp ⊢
        split at hstp
        · next hdrop =>
          simp only [hdrop, ↓reduceIte]
          cases hsd : selfDestructRef? with
          | none =>
            rw [hsd] at hstp; dsimp only at hstp
            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp
          | some dRef =>
            rw [hsd] at hstp; dsimp only at hstp ⊢
            split at hstp
            · cases hstp
            · next p hds =>
              rcases p with ⟨fnName, nxtSt⟩
              have hstp'' := except_pure_ok_eq hstp; cases hstp''
              have hdsW := internDropShimForDestruct?_worklist_step T bundle traitId rSelf dRef s nxtSt fnName hd hds
              refine ⟨hdsW.1, ?_⟩
              simp only [hdsW.2, pure, Except.pure]
        · next hnot =>
          simp only [hnot, Bool.false_eq_true, ↓reduceIte]
          try dsimp only at hstp
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp)
        curSt loopRes.1 SpecMap.empty loopRes.2 hfor
    have hcurW : WorklistStepInv st curSt := ⟨fun _ h => h, fun _ h => Or.inl h⟩
    refine ⟨WorklistStepInv.trans (WorklistStepInv.trans hcurW hloop.1) ⟨fun _ h => h, fun _ h => Or.inl h⟩, ?_⟩
    erw [hloop.2]
    rfl

private theorem internVTable?_loop_wl (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtEnv : MonoEnv) (vt : PolyVTableDecl) (rSelf : ResolvedTy)
    (sz : Size) (al : Align) (cells : SpecList (Offset × Size))
    (selfDestructRef? : Option ResolvedTraitRef) (st st' : MonoState) (vtName : VTableName)
    (fuel' : Nat) (hd : MonoKey × FnName)
    (ih_vt : ∀ gid env s s' vn, internVTable? T bundle gid env s fuel' = .ok (vn, s') →
      WorklistStepInv s s' ∧ internVTable? T bundle gid env (withWlHead hd s) fuel' = .ok (vn, withWlHead hd s'))
    (ih_svt : ∀ iid env s s' vn, internSynthesizedVTable? T bundle iid env s fuel' = .ok (vn, s') →
      WorklistStepInv s s' ∧ internSynthesizedVTable? T bundle iid env (withWlHead hd s) fuel' = .ok (vn, withWlHead hd s'))
    (h : (do
      let vtName : VTableName := ⟨mkName st.nextVTableId⟩
      let mut curSt : MonoState := {
        st with
          vtableAssigned := ({ globalId, env := vtEnv }, vtName) :: st.vtableAssigned
          nextVTableId := st.nextVTableId + 1
      }
      let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
      for (slotIdx, mFun) in vt.methods do
        let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun mFun) curSt
        curSt := nxtSt
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      for ss in vt.superSlots do
        let (superVtName, nxtSt) ← match ss.target with
          | .Global gid tArgs cArgs trArgs => do
            let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
            let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
            let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
            let subEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents }
            internVTable? T bundle gid subEnv curSt fuel'
          | .TraitRef trId => do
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
      pure (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })) = .ok (vtName, st')) :
    WorklistStepInv st st' ∧
    (do
      let st0 := withWlHead hd st
      let vtName : VTableName := ⟨mkName st0.nextVTableId⟩
      let mut curSt : MonoState := {
        st0 with
          vtableAssigned := ({ globalId, env := vtEnv }, vtName) :: st0.vtableAssigned
          nextVTableId := st0.nextVTableId + 1
      }
      let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
      for (slotIdx, mFun) in vt.methods do
        let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun mFun) curSt
        curSt := nxtSt
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      for ss in vt.superSlots do
        let (superVtName, nxtSt) ← match ss.target with
          | .Global gid tArgs cArgs trArgs => do
            let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
            let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
            let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
            let subEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents }
            internVTable? T bundle gid subEnv curSt fuel'
          | .TraitRef trId => do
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
      pure (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })) = .ok (vtName, withWlHead hd st') := by
  try dsimp only [pure, Except.pure] at h ⊢
  try simp only [except_pure_bind_eq] at h ⊢
  try dsimp only at h ⊢
  obtain ⟨loop1Res, hfor1, h⟩ := except_bind_ok h
  obtain ⟨loop2Res, hfor2, hret⟩ := except_bind_ok h
  have hret' := except_pure_ok_eq hret; cases hret'
  let curSt : MonoState := {
    st with
      vtableAssigned := ({ globalId, env := vtEnv }, ⟨mkName st.nextVTableId⟩) :: st.vtableAssigned
      nextVTableId := st.nextVTableId + 1
  }
  have hloop1 := list_forIn_worklist_step vt.methods _ hd (fun p _ s b stp hstp => by
      dsimp only at hstp ⊢
      obtain ⟨⟨fnName, nxtSt⟩, hc, hstp'⟩ := except_bind_ok hstp
      have hstp'' := except_pure_ok_eq hstp'; cases hstp''
      have hcW := resolveCallee?_worklist_step T bundle vtEnv (.Fun p.2) s nxtSt fnName hd hc
      refine ⟨hcW.1, ?_⟩
      erw [hcW.2]; rfl)
      curSt loop1Res.1 SpecMap.empty loop1Res.2 hfor1
  have hloop2 := list_forIn_worklist_step vt.superSlots _ hd (fun ss _ s b stp hstp => by
      cases htgt : ss.target with
      | Global gid tArgs cArgs trArgs =>
        rw [htgt] at hstp; dsimp only at hstp ⊢
        obtain ⟨sTys, h1, hstp⟩ := except_bind_ok hstp
        obtain ⟨sConsts, h2, hstp⟩ := except_bind_ok hstp
        obtain ⟨sTrs, h3, hstp⟩ := except_bind_ok hstp
        obtain ⟨⟨superVtName, nxtSt⟩, hv, hrest⟩ := except_bind_ok hstp
        have hrest' := except_pure_ok_eq hrest; cases hrest'
        have hvW := ih_vt gid _ s nxtSt superVtName hv
        have hgW := internSuperVTableGetter?_worklist_step superVtName ss.superTraitId nxtSt hd
        refine ⟨WorklistStepInv.trans hvW.1 hgW.1, ?_⟩
        simp only [h1, h2, h3, bind, Except.bind]
        erw [hvW.2]
        simp only [congrArg Prod.fst hgW.2, congrArg Prod.snd hgW.2]
      | TraitRef trId =>
        rw [htgt] at hstp; dsimp only at hstp ⊢
        obtain ⟨tr, htr, hstp⟩ := except_bind_ok hstp
        rw [htr]; try dsimp only [bind, Except.bind] at hstp ⊢
        cases tr with
        | Impl sImplId sImplTys sImplConsts sImplTrs =>
          try dsimp only [bind, Except.bind] at hstp ⊢
          obtain ⟨sTimpl, hti, hstp⟩ := except_bind_ok hstp
          rw [hti]; try dsimp only [bind, Except.bind] at hstp ⊢
          cases hvgi : sTimpl.vtableGlobalId with
          | some sVtGid =>
            rw [hvgi] at hstp
            obtain ⟨⟨superVtName, nxtSt⟩, hv, hrest⟩ := except_bind_ok hstp
            have hrest' := except_pure_ok_eq hrest; cases hrest'
            have hvW := ih_vt sVtGid { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
              s nxtSt superVtName hv
            have hgW := internSuperVTableGetter?_worklist_step superVtName ss.superTraitId nxtSt hd
            refine ⟨WorklistStepInv.trans hvW.1 hgW.1, ?_⟩
            simp only [hvW.2, congrArg Prod.fst hgW.2, congrArg Prod.snd hgW.2]
          | none =>
            rw [hvgi] at hstp
            obtain ⟨⟨superVtName, nxtSt⟩, hv, hrest⟩ := except_bind_ok hstp
            have hrest' := except_pure_ok_eq hrest; cases hrest'
            have hvW := ih_svt sImplId { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
              s nxtSt superVtName hv
            have hgW := internSuperVTableGetter?_worklist_step superVtName ss.superTraitId nxtSt hd
            refine ⟨WorklistStepInv.trans hvW.1 hgW.1, ?_⟩
            simp only [hvW.2, congrArg Prod.fst hgW.2, congrArg Prod.snd hgW.2]
        | Builtin sTid _ _ =>
          try dsimp only [bind, Except.bind] at hstp ⊢
          obtain ⟨⟨superVtName, nxtSt⟩, hv, hrest⟩ := except_bind_ok hstp
          have hrest' := except_pure_ok_eq hrest; cases hrest'
          have hvW := internBuiltinSizedVTable?_worklist_step T bundle sTid rSelf selfDestructRef? s nxtSt superVtName hd hv
          have hgW := internSuperVTableGetter?_worklist_step superVtName ss.superTraitId nxtSt hd
          refine ⟨WorklistStepInv.trans hvW.1 hgW.1, ?_⟩
          erw [hvW.2]
          simp only [congrArg Prod.fst hgW.2, congrArg Prod.snd hgW.2]
        | _ =>
          try dsimp only at hstp
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp)
      loop1Res.1 loop2Res.1 loop1Res.2 loop2Res.2 hfor2
  have hcurW : WorklistStepInv st curSt := ⟨fun _ h => h, fun _ h => Or.inl h⟩
  refine ⟨WorklistStepInv.trans hcurW (WorklistStepInv.trans hloop1.1
    (WorklistStepInv.trans hloop2.1 ⟨fun _ h => h, fun _ h => Or.inl h⟩)), ?_⟩
  erw [hloop1.2]
  dsimp only [bind, Except.bind]
  erw [hloop2.2]

private theorem internSynthVTable?_loop_wl (T : Type) [Target T] (bundle : PolyBundle)
    (implId : Nat) (vtEnv : MonoEnv) (timpl : PolyTraitImpl) (td : PolyTraitDecl)
    (rSelf : ResolvedTy) (sz : Size) (al : Align) (cells : SpecList (Offset × Size))
    (selfDestructRef? : Option ResolvedTraitRef)
    (st st' : MonoState) (vtName : VTableName) (fuel' : Nat) (hd : MonoKey × FnName)
    (ih_vt : ∀ gid env s s' vn, internVTable? T bundle gid env s fuel' = .ok (vn, s') →
      WorklistStepInv s s' ∧ internVTable? T bundle gid env (withWlHead hd s) fuel' = .ok (vn, withWlHead hd s'))
    (ih_svt : ∀ iid env s s' vn, internSynthesizedVTable? T bundle iid env s fuel' = .ok (vn, s') →
      WorklistStepInv s s' ∧ internSynthesizedVTable? T bundle iid env (withWlHead hd s) fuel' = .ok (vn, withWlHead hd s'))
    (h : (do
      let vtName : VTableName := ⟨mkName st.nextVTableId⟩
      let mut curSt : MonoState := {
        st with
          synthVTables := ((implId, vtEnv), vtName) :: st.synthVTables
          nextVTableId := st.nextVTableId + 1
      }
      let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
      let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
      for slotIdx in slots do
        let fnName ←
          match td.vtableMethodMap.find? (fun (p : Nat × Nat) => p.2 == slotIdx) with
          | some (methodId, _) =>
            let some (_, methodFun) := timpl.methods.find? (fun (p : Nat × PolyFunRef) => p.1 == methodId)
              | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {methodId} for vtable slot {slotIdx}"
            let (nm, nxtSt) ← internVTableMethodShim? T bundle td methodId vtEnv methodFun curSt
            curSt := nxtSt
            pure nm
          | none =>
            if td.vtableMethodSlots.isNone then
              let some (_, methodFun) := timpl.methods.find? (fun (p : Nat × PolyFunRef) => p.1 == slotIdx)
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {slotIdx} for synthesized vtable"
              let (nm, nxtSt) ← internVTableMethodShim? T bundle td slotIdx vtEnv methodFun curSt
              curSt := nxtSt
              pure nm
            else if td.dropSlot? == some slotIdx then
              let some dRef := selfDestructRef?
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing Self: Destruct proof for vtable slot {slotIdx}"
              let (nm, nxtSt) ← internDropShimForDestruct? T bundle td.id rSelf dRef curSt
              curSt := nxtSt
              pure nm
            else if let some (_, impIdx, superTraitId) := td.superTraitSlots.find? (fun (p : Nat × Nat × Nat) => p.1 == slotIdx) then
              let some superTrId := timpl.impliedTraitRefs[impIdx]?
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {impIdx} for supertrait slot {slotIdx}"
              let (superVtName, nxtSt) ← match ← resolveTraitRef? T bundle vtEnv superTrId with
                | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                  let sTimpl ← findTraitImpl? bundle sImplId
                  let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                  match sTimpl.vtableGlobalId with
                  | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
                  | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
                | .Builtin sTid _ _ =>
                  internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
                | other =>
                  throw s!"TraitImpl `{timpl.name}` (#{implId}) supertrait slot {slotIdx} resolved to {repr other}"
              curSt := nxtSt
              let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName superTraitId curSt
              curSt := nxtSt2
              pure getterFn
            else
              throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method for vtable slot {slotIdx}"
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      let vtable : VTable := {
        trait_name := ⟨mkName td.id⟩
        size := sz
        align := al
        cells
        methods := methodsMap
      }
      pure (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })) = .ok (vtName, st')) :
    WorklistStepInv st st' ∧
    (do
      let st0 := withWlHead hd st
      let vtName : VTableName := ⟨mkName st0.nextVTableId⟩
      let mut curSt : MonoState := {
        st0 with
          synthVTables := ((implId, vtEnv), vtName) :: st0.synthVTables
          nextVTableId := st0.nextVTableId + 1
      }
      let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
      let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
      for slotIdx in slots do
        let fnName ←
          match td.vtableMethodMap.find? (fun (p : Nat × Nat) => p.2 == slotIdx) with
          | some (methodId, _) =>
            let some (_, methodFun) := timpl.methods.find? (fun (p : Nat × PolyFunRef) => p.1 == methodId)
              | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {methodId} for vtable slot {slotIdx}"
            let (nm, nxtSt) ← internVTableMethodShim? T bundle td methodId vtEnv methodFun curSt
            curSt := nxtSt
            pure nm
          | none =>
            if td.vtableMethodSlots.isNone then
              let some (_, methodFun) := timpl.methods.find? (fun (p : Nat × PolyFunRef) => p.1 == slotIdx)
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {slotIdx} for synthesized vtable"
              let (nm, nxtSt) ← internVTableMethodShim? T bundle td slotIdx vtEnv methodFun curSt
              curSt := nxtSt
              pure nm
            else if td.dropSlot? == some slotIdx then
              let some dRef := selfDestructRef?
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing Self: Destruct proof for vtable slot {slotIdx}"
              let (nm, nxtSt) ← internDropShimForDestruct? T bundle td.id rSelf dRef curSt
              curSt := nxtSt
              pure nm
            else if let some (_, impIdx, superTraitId) := td.superTraitSlots.find? (fun (p : Nat × Nat × Nat) => p.1 == slotIdx) then
              let some superTrId := timpl.impliedTraitRefs[impIdx]?
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {impIdx} for supertrait slot {slotIdx}"
              let (superVtName, nxtSt) ← match ← resolveTraitRef? T bundle vtEnv superTrId with
                | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                  let sTimpl ← findTraitImpl? bundle sImplId
                  let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                  match sTimpl.vtableGlobalId with
                  | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
                  | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
                | .Builtin sTid _ _ =>
                  internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
                | other =>
                  throw s!"TraitImpl `{timpl.name}` (#{implId}) supertrait slot {slotIdx} resolved to {repr other}"
              curSt := nxtSt
              let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName superTraitId curSt
              curSt := nxtSt2
              pure getterFn
            else
              throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method for vtable slot {slotIdx}"
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      let vtable : VTable := {
        trait_name := ⟨mkName td.id⟩
        size := sz
        align := al
        cells
        methods := methodsMap
      }
      pure (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })) = .ok (vtName, withWlHead hd st') := by
  try dsimp only [pure, Except.pure] at h ⊢
  try simp only [except_pure_bind_eq] at h ⊢
  try dsimp only at h ⊢
  obtain ⟨loopRes, hfor, hret⟩ := except_bind_ok h
  have hret' := except_pure_ok_eq hret; cases hret'
  let curSt : MonoState := {
    st with
      synthVTables := ((implId, vtEnv), ⟨mkName st.nextVTableId⟩) :: st.synthVTables
      nextVTableId := st.nextVTableId + 1
  }
  have hloop := list_forIn_worklist_step
      (td.vtableMethodSlots.getD (List.range td.methods.length)) _ hd (fun slotIdx _ s b stp hstp => by
      dsimp only at hstp ⊢
      cases hvm : td.vtableMethodMap.find? (fun p => p.2 == slotIdx) with
      | some mpair =>
        rw [hvm] at hstp; dsimp only at hstp ⊢
        cases hmf : timpl.methods.find? (fun p => p.1 == mpair.1) with
        | none =>
          rw [hmf] at hstp; dsimp only at hstp
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp
        | some mpair2 =>
          rw [hmf] at hstp; try dsimp only at hstp ⊢
          obtain ⟨⟨fnName, nxtSt⟩, hc, hstp⟩ := except_bind_ok hstp
          try dsimp only [pure, Except.pure, bind, Except.bind] at hstp ⊢
          have hstp2' := except_pure_ok_eq hstp; cases hstp2'
          have hcW := internVTableMethodShim?_worklist_step T bundle td mpair.1 vtEnv mpair2.2 s nxtSt fnName hd hc
          refine ⟨hcW.1, ?_⟩
          erw [hcW.2]
      | none =>
        rw [hvm] at hstp; dsimp only at hstp ⊢
        cases hnone : td.vtableMethodSlots.isNone with
        | true =>
          simp only [hnone, ↓reduceIte] at hstp ⊢
          cases hmf : timpl.methods.find? (fun p => p.1 == slotIdx) with
          | none =>
            rw [hmf] at hstp; dsimp only at hstp
            simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp
          | some mpair2 =>
            rw [hmf] at hstp; try dsimp only at hstp ⊢
            obtain ⟨⟨fnName, nxtSt⟩, hc, hstp⟩ := except_bind_ok hstp
            try dsimp only [pure, Except.pure, bind, Except.bind] at hstp ⊢
            have hstp2' := except_pure_ok_eq hstp; cases hstp2'
            have hcW := internVTableMethodShim?_worklist_step T bundle td slotIdx vtEnv mpair2.2 s nxtSt fnName hd hc
            refine ⟨hcW.1, ?_⟩
            erw [hcW.2]
        | false =>
          simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hstp ⊢
          cases hdrop : (td.dropSlot? == some slotIdx) with
          | true =>
            simp only [hdrop, ↓reduceIte] at hstp ⊢
            cases hsdRef : selfDestructRef? with
            | none =>
              rw [hsdRef] at hstp; dsimp only at hstp
              simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp
            | some dRef =>
              rw [hsdRef] at hstp; try dsimp only at hstp ⊢
              obtain ⟨⟨fnName, nxtSt⟩, hds, hstp⟩ := except_bind_ok hstp
              try dsimp only [pure, Except.pure, bind, Except.bind] at hstp ⊢
              have hstp2' := except_pure_ok_eq hstp; cases hstp2'
              have hdsW := internDropShimForDestruct?_worklist_step T bundle td.id rSelf dRef s nxtSt fnName hd hds
              refine ⟨hdsW.1, ?_⟩
              erw [hdsW.2]
          | false =>
            simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hstp ⊢
            cases hsup : td.superTraitSlots.find? (fun p => p.1 == slotIdx) with
            | none =>
              rw [hsup] at hstp; dsimp only at hstp
              simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp
            | some supSlot =>
              rw [hsup] at hstp; dsimp only at hstp ⊢
              cases himp2 : timpl.impliedTraitRefs[supSlot.2.1]? with
              | none =>
                rw [himp2] at hstp; dsimp only at hstp
                simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp
              | some superTrId =>
                rw [himp2] at hstp; try dsimp only at hstp ⊢
                obtain ⟨tr, htr, hstp⟩ := except_bind_ok hstp
                (try rw [htr] at ⊢); try dsimp only [bind, Except.bind] at hstp ⊢
                cases tr with
                | Impl sImplId sImplTys sImplConsts sImplTrs =>
                  try dsimp only [bind, Except.bind] at hstp ⊢
                  obtain ⟨sTimpl, hti, hstp⟩ := except_bind_ok hstp
                  (try rw [hti] at ⊢); try dsimp only [bind, Except.bind] at hstp ⊢
                  cases hvgi : sTimpl.vtableGlobalId with
                  | some sVtGid =>
                    (try rw [hvgi] at hstp); (try rw [hvgi] at ⊢); try dsimp only [bind, Except.bind] at hstp ⊢
                    obtain ⟨⟨superVtName, nxtSt⟩, hv, hstp⟩ := except_bind_ok hstp
                    try dsimp only [pure, Except.pure, bind, Except.bind] at hstp ⊢
                    have hrest2' := except_pure_ok_eq hstp; cases hrest2'
                    have hvW := ih_vt sVtGid { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                      s nxtSt superVtName hv
                    have hgW := internSuperVTableGetter?_worklist_step superVtName supSlot.2.2 nxtSt hd
                    refine ⟨WorklistStepInv.trans hvW.1 hgW.1, ?_⟩
                    erw [hvW.2]
                    try simp only [congrArg Prod.fst hgW.2, congrArg Prod.snd hgW.2]
                  | none =>
                    (try rw [hvgi] at hstp); (try rw [hvgi] at ⊢); try dsimp only [bind, Except.bind] at hstp ⊢
                    obtain ⟨⟨superVtName, nxtSt⟩, hv, hstp⟩ := except_bind_ok hstp
                    try dsimp only [pure, Except.pure, bind, Except.bind] at hstp ⊢
                    have hrest2' := except_pure_ok_eq hstp; cases hrest2'
                    have hvW := ih_svt sImplId { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                      s nxtSt superVtName hv
                    have hgW := internSuperVTableGetter?_worklist_step superVtName supSlot.2.2 nxtSt hd
                    refine ⟨WorklistStepInv.trans hvW.1 hgW.1, ?_⟩
                    erw [hvW.2]
                    try simp only [congrArg Prod.fst hgW.2, congrArg Prod.snd hgW.2]
                | Builtin sTid _ _ =>
                  try dsimp only [bind, Except.bind] at hstp ⊢
                  obtain ⟨⟨superVtName, nxtSt⟩, hv, hstp⟩ := except_bind_ok hstp
                  try dsimp only [pure, Except.pure, bind, Except.bind] at hstp ⊢
                  have hrest2' := except_pure_ok_eq hstp; cases hrest2'
                  have hvW := internBuiltinSizedVTable?_worklist_step T bundle sTid rSelf selfDestructRef? s nxtSt superVtName hd hv
                  have hgW := internSuperVTableGetter?_worklist_step superVtName supSlot.2.2 nxtSt hd
                  refine ⟨WorklistStepInv.trans hvW.1 hgW.1, ?_⟩
                  erw [hvW.2]
                  try simp only [congrArg Prod.fst hgW.2, congrArg Prod.snd hgW.2]
                | _ =>
                  try dsimp only at hstp
                  simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp)
      curSt loopRes.1 SpecMap.empty loopRes.2 hfor
  have hcurW : WorklistStepInv st curSt := ⟨fun _ h => h, fun _ h => Or.inl h⟩
  refine ⟨WorklistStepInv.trans hcurW (WorklistStepInv.trans hloop.1 ⟨fun _ h => h, fun _ h => Or.inl h⟩), ?_⟩
  erw [hloop.2]
  dsimp only [bind, Except.bind]

mutual
  private theorem internVTable?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
      (globalId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName)
      (fuel : Nat) (hd : MonoKey × FnName)
      (h : internVTable? T bundle globalId vtEnv st fuel = .ok (vtName, st')) :
      WorklistStepInv st st' ∧
      internVTable? T bundle globalId vtEnv (withWlHead hd st) fuel = .ok (vtName, withWlHead hd st') := by
    cases fuel with
    | zero =>
      unfold internVTable? at h
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | succ fuel' =>
      unfold internVTable? at h ⊢; dsimp only at h ⊢
      cases hfind : st.vtableAssigned.find? (fun p => p.1 == ({ globalId, env := vtEnv } : VTableMonoKey)) with
      | some p =>
        rw [hfind] at h; have h' := except_pure_ok_eq h; cases h'
        exact ⟨WorklistStepInv.refl st, rfl⟩
      | none =>
        rw [hfind] at h; dsimp only at h ⊢
        obtain ⟨vt, hvt, h⟩ := except_bind_ok h
        rw [hvt]; simp only [bind, Except.bind] at h ⊢
        obtain ⟨rSelf, hrSelf, h⟩ := except_bind_ok h
        rw [hrSelf]; try dsimp only at h ⊢
        cases hlay : rSelf.pointee.layout
        all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
        rw [hlay] at h; dsimp only at h ⊢
        rename_i sz al
        cases hcell : rSelf.pointee.unsafe_cells
        all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
        rw [hcell] at h; dsimp only at h ⊢
        rename_i cells
        cases htimpl : bundle.traitImpls.find? (fun ti =>
          ti.vtableGlobalId == some globalId && ti.numTypeVars == vt.numTypeVars &&
          ti.numConstVars == vt.numConstVars && ti.numTraitClauses == vt.numTraitClauses) <;>
          (rw [htimpl] at h; try dsimp only at h ⊢)
        · exact internVTable?_loop_wl T bundle globalId vtEnv vt rSelf sz al cells none st st' vtName fuel' hd
            (fun gid env s s' vn => internVTable?_worklist_step T bundle gid env s s' vn fuel' hd)
            (fun iid env s s' vn => internSynthesizedVTable?_worklist_step T bundle iid env s s' vn fuel' hd) h
        · rename_i timpl
          obtain ⟨td, htd0, h⟩ := except_bind_ok h
          rw [htd0]; dsimp only at h ⊢
          cases hsd0 : td.selfDestructClauseIdx? <;> (rw [hsd0] at h; try dsimp only at h ⊢)
          · exact internVTable?_loop_wl T bundle globalId vtEnv vt rSelf sz al cells none st st' vtName fuel' hd
              (fun gid env s s' vn => internVTable?_worklist_step T bundle gid env s s' vn fuel' hd)
              (fun iid env s s' vn => internSynthesizedVTable?_worklist_step T bundle iid env s s' vn fuel' hd) h
          · rename_i dIdx
            cases himp0 : timpl.impliedTraitRefs[dIdx]? <;> (rw [himp0] at h; try dsimp only at h ⊢)
            · exact internVTable?_loop_wl T bundle globalId vtEnv vt rSelf sz al cells none st st' vtName fuel' hd
                (fun gid env s s' vn => internVTable?_worklist_step T bundle gid env s s' vn fuel' hd)
                (fun iid env s s' vn => internSynthesizedVTable?_worklist_step T bundle iid env s s' vn fuel' hd) h
            · obtain ⟨dRef0, hdRef0, h⟩ := except_bind_ok h
              rw [hdRef0]; dsimp only at h ⊢
              exact internVTable?_loop_wl T bundle globalId vtEnv vt rSelf sz al cells (some dRef0) st st' vtName fuel' hd
                (fun gid env s s' vn => internVTable?_worklist_step T bundle gid env s s' vn fuel' hd)
                (fun iid env s s' vn => internSynthesizedVTable?_worklist_step T bundle iid env s s' vn fuel' hd) h

  private theorem internSynthesizedVTable?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
      (implId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName)
      (fuel : Nat) (hd : MonoKey × FnName)
      (h : internSynthesizedVTable? T bundle implId vtEnv st fuel = .ok (vtName, st')) :
      WorklistStepInv st st' ∧
      internSynthesizedVTable? T bundle implId vtEnv (withWlHead hd st) fuel = .ok (vtName, withWlHead hd st') := by
    cases fuel with
    | zero =>
      unfold internSynthesizedVTable? at h
      simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | succ fuel' =>
      unfold internSynthesizedVTable? at h ⊢; dsimp only at h ⊢
      cases hfind : st.synthVTables.find? (fun p => p.1 == (implId, vtEnv)) with
      | some p =>
        rw [hfind] at h; have h' := except_pure_ok_eq h; cases h'
        exact ⟨WorklistStepInv.refl st, rfl⟩
      | none =>
        rw [hfind] at h; dsimp only at h ⊢
        obtain ⟨timpl, htimpl, h⟩ := except_bind_ok h
        rw [htimpl]; try dsimp only [bind, Except.bind] at h ⊢
        obtain ⟨td, htd, h⟩ := except_bind_ok h
        rw [htd]; try dsimp only [bind, Except.bind] at h ⊢
        cases hsp : timpl.implTypeArgs[0]? with
        | none => rw [hsp] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        | some selfPolyTy =>
          rw [hsp] at h; dsimp only at h ⊢
          obtain ⟨rSelf, hrSelf, h⟩ := except_bind_ok h
          rw [hrSelf]; try dsimp only at h ⊢
          cases hlay : rSelf.pointee.layout
          all_goals (try (rw [hlay] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
          rw [hlay] at h; dsimp only at h ⊢
          rename_i sz al
          cases hcell : rSelf.pointee.unsafe_cells
          all_goals (try (rw [hcell] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
          rw [hcell] at h; dsimp only at h ⊢
          rename_i cells
          cases hsd : td.selfDestructClauseIdx? <;> (rw [hsd] at h; try dsimp only at h ⊢)
          · exact internSynthVTable?_loop_wl T bundle implId vtEnv timpl td rSelf sz al cells none st st' vtName fuel' hd
              (fun gid env s s' vn => internVTable?_worklist_step T bundle gid env s s' vn fuel' hd)
              (fun iid env s s' vn => internSynthesizedVTable?_worklist_step T bundle iid env s s' vn fuel' hd) h
          · rename_i dIdx
            cases himp : timpl.impliedTraitRefs[dIdx]? <;> (rw [himp] at h; try dsimp only at h ⊢)
            · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
            · obtain ⟨dRef0, hdRef0, h⟩ := except_bind_ok h
              rw [hdRef0]
              exact internSynthVTable?_loop_wl T bundle implId vtEnv timpl td rSelf sz al cells (some dRef0) st st' vtName fuel' hd
                (fun gid env s s' vn => internVTable?_worklist_step T bundle gid env s s' vn fuel' hd)
                (fun iid env s s' vn => internSynthesizedVTable?_worklist_step T bundle iid env s s' vn fuel' hd) h
end

private theorem lowerConst?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (c : PolyConst) (expectedTy : Ty) (st st' : MonoState) (ve : ValueExpr) (hd : MonoKey × FnName)
    (h : lowerConst? T bundle env c expectedTy st = .ok (ve, st')) :
    WorklistStepInv st st' ∧
    lowerConst? T bundle env c expectedTy (withWlHead hd st) = .ok (ve, withWlHead hd st') := by
  cases c with
  | Bool _ | PtrNoProvenance _ =>
    unfold lowerConst? at h; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
  | Int _ _ =>
    unfold lowerConst? at h ⊢
    cases expectedTy <;> (dsimp only at h ⊢; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩)
  | Var depth _ =>
    unfold lowerConst? at h ⊢; dsimp only at h ⊢
    cases hdep : (depth != 0) <;> simp only [hdep, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · split at h <;> try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
      split at h <;> (cases h; exact ⟨WorklistStepInv.refl st, rfl⟩)
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | SizeOf _ | AlignOf _ | OffsetOf _ _ _ =>
    unfold lowerConst? at h ⊢; dsimp only at h ⊢
    obtain ⟨_, hr, h⟩ := except_bind_ok h
    rw [hr]; simp only [bind, Except.bind] at h ⊢
    cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
  | TypeId _ | Unsupported _ =>
    unfold lowerConst? at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | FnPtr _ _ _ _ | TraitFnPtr _ _ _ _ _ _ =>
    unfold lowerConst? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨fnName, nxtSt⟩, hc, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hcW := resolveCallee?_worklist_step T bundle env _ st nxtSt fnName hd hc
    refine ⟨hcW.1, ?_⟩
    simp only [bind, Except.bind, hcW.2, pure, Except.pure]
  | GlobalRef declId _ _ =>
    unfold lowerConst? at h ⊢; dsimp only at h ⊢
    cases hgf : bundle.globals.find? (·.id == declId) with
    | none =>
      rw [hgf] at h; dsimp only at h ⊢
      cases hmk : (expectedTy.metaKind != PointerMetaKind.None)
      · simp only [hmk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h ⊢
        cases h
        have hm := markGlobalUsed_worklist_step st declId hd
        refine ⟨hm.1, ?_⟩
        rw [hm.2]
      · simp only [hmk, ↓reduceIte, bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | some g =>
      rw [hgf] at h; dsimp only at h ⊢
      cases htl : g.isThreadLocal
      · simp only [htl, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hmk : (expectedTy.metaKind != PointerMetaKind.None)
        · simp only [hmk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h ⊢
          cases h
          have hm := markGlobalUsed_worklist_step st declId hd
          refine ⟨hm.1, ?_⟩
          rw [hm.2]
        · simp only [hmk, ↓reduceIte, bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [htl, ↓reduceIte, bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | VTablePtr globalId _ tArgs cArgs trArgs =>
    unfold lowerConst? at h ⊢; dsimp only at h ⊢
    obtain ⟨_, h1, h⟩ := except_bind_ok h
    obtain ⟨_, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h
    obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hvW := internVTable?_worklist_step T bundle globalId _ st nxtSt vtName 32 hd hv
    refine ⟨hvW.1, ?_⟩
    simp only [h1, h2, h3, bind, Except.bind, hvW.2, pure, Except.pure]
  | TraitVTablePtr trId _ =>
    unfold lowerConst? at h ⊢; dsimp only at h ⊢
    obtain ⟨rr, hrr, h⟩ := except_bind_ok h
    rw [hrr]; simp only [bind, Except.bind] at h ⊢
    cases rr with
    | Impl implId _ _ _ =>
      dsimp only at h ⊢
      obtain ⟨timpl, hti, h⟩ := except_bind_ok h
      rw [hti]; dsimp only at h ⊢
      cases hvgi : timpl.vtableGlobalId with
      | some vtGid =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        have hvW := internVTable?_worklist_step T bundle vtGid _ st nxtSt vtName 32 hd hv
        refine ⟨hvW.1, ?_⟩
        simp only [hvW.2, pure, Except.pure]
      | none =>
        rw [hvgi] at h
        obtain ⟨⟨vtName, nxtSt⟩, hv, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        have hvW := internSynthesizedVTable?_worklist_step T bundle implId _ st nxtSt vtName 32 hd hv
        refine ⟨hvW.1, ?_⟩
        simp only [hvW.2, pure, Except.pure]
    | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | TraitConst trId cid =>
    unfold lowerConst? at h ⊢; dsimp only at h ⊢
    obtain ⟨rr, hrr, h⟩ := except_bind_ok h
    rw [hrr]; simp only [bind, Except.bind] at h ⊢
    cases rr with
    | Impl implId _ _ _ =>
      dsimp only at h ⊢
      obtain ⟨timpl, hti, h⟩ := except_bind_ok h
      rw [hti]; dsimp only at h ⊢
      cases hcf : timpl.consts.find? (fun p => p.1 == cid) with
      | none => rw [hcf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      | some cpair =>
        rw [hcf] at h; dsimp only at h ⊢
        cases hbg : bundle.globals.find? (fun x => x.id == cpair.2.declId) with
        | none => rw [hbg] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        | some g =>
          rw [hbg] at h; dsimp only at h ⊢
          cases hnone : g.bytes.isNone <;> simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h ⊢
          · cases hmk : (expectedTy.metaKind != PointerMetaKind.None)
            · simp only [hmk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h ⊢
              cases h
              have hm := markGlobalUsed_worklist_step st cpair.2.declId hd
              refine ⟨hm.1, ?_⟩
              rw [hm.2]
            · simp only [hmk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
          · cases hgl : g.isLocal
            · cases hprop : g.isStdSizedTypeProp
              · simp only [hgl, hprop, Bool.false_or, Bool.not_false, ↓reduceIte] at h ⊢
                simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
              · simp only [hgl, hprop, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hev : evalSizedTypePropInt? T g.name _ expectedTy with
                | none => rw [hev] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
                | some n =>
                  rw [hev] at h; dsimp only at h ⊢
                  by_cases hbool : (expectedTy == Ty.Bool) = true <;>
                    simp only [hbool, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
                    (cases h; exact ⟨WorklistStepInv.refl st, rfl⟩)
            · simp only [hgl, Bool.true_or, ↓reduceIte] at h ⊢
              simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h

mutual
  private theorem lowerPlaceCore?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (st st' : MonoState) (pe : PlaceExpr) (tree : PointeeOnlyTree)
      (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
      (allowPointeeOnly : Bool) (localTrees : List (Nat × PointeeOnlyTree))
      (hd : MonoKey × FnName)
      (h : lowerPlaceCore? T bundle env p st promotedSubs noRetagLocals allowPointeeOnly localTrees =
        .ok (pe, tree, st')) :
      WorklistStepInv st st' ∧
      lowerPlaceCore? T bundle env p (withWlHead hd st) promotedSubs noRetagLocals allowPointeeOnly localTrees =
        .ok (pe, tree, withWlHead hd st') := by
    cases p with
    | Local id =>
      unfold lowerPlaceCore? at h ⊢; dsimp only at h ⊢
      cases hps : promotedSubs.find? (·.1 == id) with
      | none =>
        rw [hps] at h; dsimp only [pure, Except.pure] at h ⊢
        cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
      | some sub =>
        rw [hps] at h; dsimp only [pure, Except.pure] at h ⊢
        cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
    | Global declId _ _ =>
      unfold lowerPlaceCore? at h ⊢; dsimp only at h ⊢
      cases hgf : bundle.globals.find? (·.id == declId) with
      | none => rw [hgf] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      | some g =>
        rw [hgf] at h; dsimp only at h ⊢
        cases htl : g.isThreadLocal
        · simp only [htl, Bool.false_eq_true, ↓reduceIte] at h ⊢
          obtain ⟨gRes, hgRes, h⟩ := except_bind_ok h
          rw [hgRes]; simp only [bind, Except.bind] at h ⊢
          cases hmk : gRes.ty.metaKind
          · rw [hmk] at h; dsimp only at h ⊢
            have h' := except_pure_ok_eq h; cases h'
            have hm := markGlobalUsed_worklist_step st declId hd
            refine ⟨hm.1, ?_⟩
            simp only [pure, Except.pure, hm.2]
          all_goals (
            rw [hmk] at h; dsimp only at h ⊢
            cases hpm : g.ptrMetadata? with
            | none => rw [hpm] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
            | some pm =>
              rw [hpm] at h; dsimp only at h ⊢
              obtain ⟨⟨metaVal, st1⟩, hpmL, h⟩ := except_bind_ok h
              have h' := except_pure_ok_eq h; cases h'
              have hcW := lowerConst?_worklist_step T bundle { tyArgs := [], constArgs := [], traitArgs := [] }
                pm _ st st1 metaVal hd hpmL
              have hmW := markGlobalUsed_worklist_step st1 declId hd
              refine ⟨WorklistStepInv.trans hcW.1 hmW.1, ?_⟩
              rw [hcW.2]; simp only [pure, Except.pure, hmW.2])
        · simp only [htl, ↓reduceIte, bind, Except.bind, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    | Deref operand _ =>
      unfold lowerPlaceCore? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨opExpr, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨r, hr, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hw := lowerValue?_worklist_step T bundle env operand st st1 opExpr promotedSubs noRetagLocals localTrees hd hl
      refine ⟨hw.1, ?_⟩
      rw [hw.2]; simp only [hr, bind, Except.bind, pure, Except.pure]
    | Field root _ =>
      unfold lowerPlaceCore? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl, h⟩ := except_bind_ok h
      have hw := lowerPlaceCore?_worklist_step T bundle env root st st1 mRoot rootTree promotedSubs noRetagLocals allowPointeeOnly localTrees hd hl
      rw [hw.2]; dsimp only [bind, Except.bind] at h ⊢
      try dsimp only at h ⊢
      split at h
      all_goals try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done)
      all_goals (
        dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢
        split at h
        · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · next hok =>
          have h' := except_pure_ok_eq h; cases h'
          refine ⟨hw.1, ?_⟩
          simp only [hok, Bool.false_eq_true, ↓reduceIte])
    | Index root index =>
      unfold lowerPlaceCore? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mIdx, st2⟩, hl2, h⟩ := except_bind_ok h
      have hw1 := lowerPlaceCore?_worklist_step T bundle env root st st1 mRoot rootTree promotedSubs noRetagLocals allowPointeeOnly localTrees hd hl1
      have hw2 := lowerValue?_worklist_step T bundle env index st1 st2 mIdx promotedSubs noRetagLocals localTrees hd hl2
      rw [hw1.2]; dsimp only [bind, Except.bind] at h ⊢
      rw [hw2.2]; dsimp only [bind, Except.bind] at h ⊢
      cases rootTree
      all_goals (
        dsimp only at h ⊢
        split
        · next hc =>
          simp only [hc, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          try simp only [bind, Except.bind] at h
          cases h
        · next hc =>
          have hcf : _ = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
          have h' := except_pure_ok_eq h; cases h'
          exact ⟨WorklistStepInv.trans hw1.1 hw2.1, rfl⟩)
    | Downcast root _ _ =>
      unfold lowerPlaceCore? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mRoot, rootTree, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨disc, hdisc, h⟩ := except_bind_ok h
      have hw := lowerPlaceCore?_worklist_step T bundle env root st st1 mRoot rootTree promotedSubs noRetagLocals allowPointeeOnly localTrees hd hl
      rw [hw.2]; dsimp only [bind, Except.bind] at h ⊢
      rw [hdisc]; dsimp only [bind, Except.bind] at h ⊢
      try dsimp only at h ⊢
      split at h
      · dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢
        have h' := except_pure_ok_eq h; cases h'
        exact ⟨hw.1, rfl⟩
      · split at h <;> (
          dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢
          have h' := except_pure_ok_eq h; cases h'
          exact ⟨hw.1, rfl⟩)
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  termination_by structural p

  private theorem lowerValueList?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (st st' : MonoState) (mvs : List ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
      (localTrees : List (Nat × PointeeOnlyTree))
      (hd : MonoKey × FnName)
      (h : lowerValueList? T bundle env vs st promotedSubs noRetagLocals localTrees = .ok (mvs, st')) :
      WorklistStepInv st st' ∧
      lowerValueList? T bundle env vs (withWlHead hd st) promotedSubs noRetagLocals localTrees = .ok (mvs, withWlHead hd st') := by
    cases vs with
    | nil =>
      unfold lowerValueList? at h ⊢; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
    | cons v rest =>
      unfold lowerValueList? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mv, st1⟩, hv, h⟩ := except_bind_ok h
      obtain ⟨⟨mRest, st2⟩, hr, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hw1 := lowerValue?_worklist_step T bundle env v st st1 mv promotedSubs noRetagLocals localTrees hd hv
      have hw2 := lowerValueList?_worklist_step T bundle env rest st1 st2 mRest promotedSubs noRetagLocals localTrees hd hr
      refine ⟨WorklistStepInv.trans hw1.1 hw2.1, ?_⟩
      rw [hw1.2]; dsimp only [bind, Except.bind]
      rw [hw2.2]; rfl
  termination_by structural vs

  private theorem lowerValue?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (st st' : MonoState) (ve : ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
      (localTrees : List (Nat × PointeeOnlyTree))
      (hd : MonoKey × FnName)
      (h : lowerValue? T bundle env v st promotedSubs noRetagLocals localTrees = .ok (ve, st')) :
      WorklistStepInv st st' ∧
      lowerValue? T bundle env v (withWlHead hd st) promotedSubs noRetagLocals localTrees = .ok (ve, withWlHead hd st') := by
    cases v with
    | Constant c pty =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨mTy, hmTy, h⟩ := except_bind_ok h
      rw [hmTy]; simp only [bind, Except.bind] at h ⊢
      cases mTy
      case Enum =>
        cases c with
        | Int _ _ =>
          dsimp only at h ⊢
          split at h <;> try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
          cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
        | Var depth _ =>
          dsimp only at h ⊢
          cases hdep : (depth != 0) <;> simp only [hdep, Bool.false_eq_true, ↓reduceIte] at h ⊢
          · split at h <;> try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
            split at h <;> try (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
            cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
          · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        | _ => exact lowerConst?_worklist_step T bundle env _ _ st st' ve hd h
      case Tuple =>
        cases (‹List (Offset × Ty)›)
        · cases c <;> try exact lowerConst?_worklist_step T bundle env _ _ st st' ve hd h
          · cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
          · cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
        · exact lowerConst?_worklist_step T bundle env _ _ st st' ve hd h
      all_goals exact lowerConst?_worklist_step T bundle env _ _ st st' ve hd h
    | Tuple elems pty =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨mTy, hmTy, h⟩ := except_bind_ok h
      obtain ⟨⟨mElems, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hw := lowerValueList?_worklist_step T bundle env elems st st1 mElems promotedSubs noRetagLocals localTrees hd hl
      refine ⟨hw.1, ?_⟩
      rw [hmTy]; dsimp only [bind, Except.bind]
      rw [hw.2]; rfl
    | Repeat val count pty =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨mTy, hmTy, h⟩ := except_bind_ok h
      obtain ⟨n, hn, h⟩ := except_bind_ok h
      rw [hmTy, hn]; simp only [bind, Except.bind] at h ⊢
      split at h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · next hneg =>
        simp only [hneg, ↓reduceIte]
        obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
        have h' := except_pure_ok_eq h; cases h'
        have hw := lowerValue?_worklist_step T bundle env val st st1 mVal promotedSubs noRetagLocals localTrees hd hl
        refine ⟨hw.1, ?_⟩
        rw [hw.2]; rfl
    | Union field expr unionTy =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨mTy, hmTy, h⟩ := except_bind_ok h
      obtain ⟨⟨mExpr, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hw := lowerValue?_worklist_step T bundle env expr st st1 mExpr promotedSubs noRetagLocals localTrees hd hl
      refine ⟨hw.1, ?_⟩
      rw [hmTy]; dsimp only [bind, Except.bind]
      rw [hw.2]; rfl
    | Variant adtId variantIdx data enumTy =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨mEnumTy, hmEnumTy, h⟩ := except_bind_ok h
      obtain ⟨disc, hdisc, h⟩ := except_bind_ok h
      rw [hmEnumTy, hdisc]; simp only [bind, Except.bind] at h ⊢
      cases mEnumTy
      case Enum =>
        dsimp only at h ⊢
        cases hget : (‹SpecMap Int Variant›).get disc
        · rw [hget] at h; dsimp only at h ⊢
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · rw [hget] at h; dsimp only [pure, Except.pure] at h ⊢
          cases data with
          | Tuple elems _ =>
            dsimp only at h ⊢
            split at h
            · cases h
            · next p hl =>
              rcases p with ⟨mData, st1⟩
              try dsimp only [pure, Except.pure] at h
              have h' := except_pure_ok_eq h
              have hw := lowerValueList?_worklist_step T bundle env elems st st1 mData promotedSubs noRetagLocals localTrees hd hl
              cases h'
              refine ⟨hw.1, ?_⟩
              simp only [hw.2]
          | _ =>
            all_goals (
              dsimp only at h ⊢
              split at h
              · cases h
              · next p hl =>
                rcases p with ⟨mData, st1⟩
                try dsimp only [pure, Except.pure] at h
                have h' := except_pure_ok_eq h
                have hw := lowerValue?_worklist_step T bundle env _ st st1 mData promotedSubs noRetagLocals localTrees hd hl
                cases h'
                refine ⟨hw.1, ?_⟩
                simp only [hw.2])
      all_goals (
        dsimp only at h ⊢
        simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
    | GetDiscriminant place placeTy? =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mPlace, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      have hw := lowerPlaceCore?_worklist_step T bundle env place st st1 mPlace rTree promotedSubs noRetagLocals false localTrees hd hl
      rw [hw.2]; dsimp only [bind, Except.bind] at h ⊢
      cases placeTy? with
      | none =>
        dsimp only at h ⊢
        simp only [pure, Except.pure, ↓reduceIte] at h ⊢
        have h' := except_pure_ok_eq h; cases h'
        exact ⟨hw.1, rfl⟩
      | some ptId =>
        dsimp only at h ⊢
        obtain ⟨mPt, hmPt, h⟩ := except_bind_ok h
        rw [hmPt]; dsimp only [bind, Except.bind] at h ⊢
        simp only [pure, Except.pure] at h ⊢
        split at h <;> (have h' := except_pure_ok_eq h; cases h'; exact ⟨hw.1, rfl⟩)
    | Load place =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mPlace, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hw := lowerPlaceCore?_worklist_step T bundle env place st st1 mPlace rTree promotedSubs noRetagLocals false localTrees hd hl
      refine ⟨hw.1, ?_⟩
      rw [hw.2]; rfl
    | AddrOf target ptrTy =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mTarget, rTree, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨mPtrTy, hmPtrTy, h⟩ := except_bind_ok h
      dsimp only at h ⊢
      cases mPtrTy
      case Ptr pt =>
        dsimp only at h ⊢
        have hw := lowerPlaceCore?_worklist_step T bundle env target st st1 mTarget rTree promotedSubs noRetagLocals true localTrees hd hl
        refine ⟨?_, ?_⟩
        · split at h <;> (have h' := except_pure_ok_eq h; cases h'; exact hw.1)
        · rw [hw.2]; dsimp only [bind, Except.bind]
          rw [hmPtrTy]; dsimp only [bind, Except.bind]
          split at h <;> (have h' := except_pure_ok_eq h; cases h'; simp only [*, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])
      all_goals (simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)
    | UnOp op operand =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mOperand, st1⟩, hl, h⟩ := except_bind_ok h
      obtain ⟨res, hres, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hw := lowerValue?_worklist_step T bundle env operand st st1 mOperand promotedSubs noRetagLocals localTrees hd hl
      refine ⟨hw.1, ?_⟩
      rw [hw.2]; simp only [hres, bind, Except.bind, pure, Except.pure]
    | BinOp op left right =>
      unfold lowerValue? at h ⊢; dsimp only at h ⊢
      obtain ⟨⟨mLeft, st1⟩, hl1, h⟩ := except_bind_ok h
      obtain ⟨⟨mRight, st2⟩, hl2, h⟩ := except_bind_ok h
      obtain ⟨res, hres, h⟩ := except_bind_ok h
      have h' := except_pure_ok_eq h; cases h'
      have hw1 := lowerValue?_worklist_step T bundle env left st st1 mLeft promotedSubs noRetagLocals localTrees hd hl1
      have hw2 := lowerValue?_worklist_step T bundle env right st1 st2 mRight promotedSubs noRetagLocals localTrees hd hl2
      refine ⟨WorklistStepInv.trans hw1.1 hw2.1, ?_⟩
      rw [hw1.2]; dsimp only [bind, Except.bind]
      rw [hw2.2]; simp only [hres, pure, Except.pure]
    | SizeOf _ | AlignOf _ =>
      unfold lowerValue? at h ⊢
      obtain ⟨_, hr, h⟩ := except_bind_ok h
      rw [hr]; simp only [bind, Except.bind] at h ⊢
      cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
  termination_by structural v
end

private theorem lowerPlace?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (p : PolyPlaceExpr) (st st' : MonoState) (pe : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (hd : MonoKey × FnName)
    (h : lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees = .ok (pe, st')) :
    WorklistStepInv st st' ∧
    lowerPlace? T bundle env p (withWlHead hd st) promotedSubs noRetagLocals localTrees = .ok (pe, withWlHead hd st') := by
  unfold lowerPlace? at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨mp, tree, st1⟩, hl, h⟩ := except_bind_ok h
  have h' := except_pure_ok_eq h; cases h'
  have hw := lowerPlaceCore?_worklist_step T bundle env p st st1 mp tree promotedSubs noRetagLocals false localTrees hd hl
  refine ⟨hw.1, ?_⟩
  rw [hw.2]; rfl

private theorem lowerStmt?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (stmt : PolyStatement) (st st' : MonoState) (ms : Statement)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (hd : MonoKey × FnName)
    (h : lowerStmt? T bundle env stmt st promotedSubs noRetagLocals localTrees = .ok (ms, st')) :
    WorklistStepInv st st' ∧
    lowerStmt? T bundle env stmt (withWlHead hd st) promotedSubs noRetagLocals localTrees = .ok (ms, withWlHead hd st') := by
  cases stmt with
  | Assign dest src =>
    unfold lowerStmt? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mDest, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mSrc, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw1 := lowerPlace?_worklist_step T bundle env dest st st1 mDest promotedSubs noRetagLocals localTrees hd hl1
    have hw2 := lowerValue?_worklist_step T bundle env src st1 st2 mSrc promotedSubs noRetagLocals localTrees hd hl2
    refine ⟨WorklistStepInv.trans hw1.1 hw2.1, ?_⟩
    rw [hw1.2]; dsimp only [bind, Except.bind]
    rw [hw2.2]; rfl
  | PlaceMention p | Validate p _ | Deinit p =>
    unfold lowerStmt? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mP, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw := lowerPlace?_worklist_step T bundle env p st st1 mP promotedSubs noRetagLocals localTrees hd hl
    refine ⟨hw.1, ?_⟩
    rw [hw.2]; rfl
  | SetDiscriminant dest _ _ =>
    unfold lowerStmt? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mDest, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨disc, hdisc, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw := lowerPlace?_worklist_step T bundle env dest st st1 mDest promotedSubs noRetagLocals localTrees hd hl
    refine ⟨hw.1, ?_⟩
    rw [hw.2]; simp only [hdisc, bind, Except.bind, pure, Except.pure]
  | StorageLive _ | StorageDead _ =>
    unfold lowerStmt? at h ⊢; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩

private theorem lowerArg?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (arg : PolyArgumentExpr) (st st' : MonoState) (ma : ArgumentExpr)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (hd : MonoKey × FnName)
    (h : lowerArg? T bundle env arg st promotedSubs noRetagLocals localTrees = .ok (ma, st')) :
    WorklistStepInv st st' ∧
    lowerArg? T bundle env arg (withWlHead hd st) promotedSubs noRetagLocals localTrees = .ok (ma, withWlHead hd st') := by
  cases arg with
  | ByValue v =>
    unfold lowerArg? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mv, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw := lowerValue?_worklist_step T bundle env v st st1 mv promotedSubs noRetagLocals localTrees hd hl
    refine ⟨hw.1, ?_⟩
    rw [hw.2]; rfl
  | InPlace p =>
    unfold lowerArg? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mp, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw := lowerPlace?_worklist_step T bundle env p st st1 mp promotedSubs noRetagLocals localTrees hd hl
    refine ⟨hw.1, ?_⟩
    rw [hw.2]; rfl

private theorem lowerArgsAndRet?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (args : List PolyArgumentExpr) (ret : PolyPlaceExpr)
    (st st' : MonoState) (mArgs : List ArgumentExpr) (mRet : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree))
    (hd : MonoKey × FnName)
    (h : lowerArgsAndRet? T bundle env args ret st promotedSubs noRetagLocals localTrees = .ok (mArgs, mRet, st')) :
    WorklistStepInv st st' ∧
    lowerArgsAndRet? T bundle env args ret (withWlHead hd st) promotedSubs noRetagLocals localTrees =
      .ok (mArgs, mRet, withWlHead hd st') := by
  unfold lowerArgsAndRet? at h ⊢; dsimp only at h ⊢
  obtain ⟨loopRes, hfor, h⟩ := except_bind_ok h
  obtain ⟨⟨mRet', st2⟩, hp, hret⟩ := except_bind_ok h
  have hret' := except_pure_ok_eq hret; cases hret'
  have hloop := list_forIn_worklist_step args _ hd (fun a _ s b stp hstp => by
      obtain ⟨⟨ma, nxtSt⟩, ha, hs⟩ := except_bind_ok hstp
      have hs' := except_pure_ok_eq hs; cases hs'
      have haW := lowerArg?_worklist_step T bundle env a s nxtSt ma promotedSubs noRetagLocals localTrees hd ha
      refine ⟨haW.1, ?_⟩
      rw [haW.2]; rfl)
      st loopRes.1 [] loopRes.2 hfor
  have hpW := lowerPlace?_worklist_step T bundle env ret loopRes.1 st2 mRet' promotedSubs noRetagLocals localTrees hd hp
  refine ⟨WorklistStepInv.trans hloop.1 hpW.1, ?_⟩
  erw [hloop.2]
  dsimp only [bind, Except.bind]
  rw [hpW.2]; rfl

private theorem lowerResolvedCall?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
    (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (mArgs0 : List ArgumentExpr) (mRet : PlaceExpr)
    (nextOpt unwindOpt : Option BbName) (st st' : MonoState) (mt : Terminator)
    (inStaticInit : Bool) (calleeCyclicArgs cyclicGids : List Nat) {cyclicGraph?}
    (hd : MonoKey × FnName)
    (h : lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet nextOpt unwindOpt st
      inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, st')) :
    WorklistStepInv st st' ∧
    lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet nextOpt unwindOpt (withWlHead hd st)
      inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, withWlHead hd st') := by
  cases resolvedCallee with
  | noopDestruct =>
    unfold lowerResolvedCall? at h ⊢; dsimp only at h ⊢
    cases nextOpt <;> (cases h; exact ⟨WorklistStepInv.refl st, rfl⟩)
  | mono key =>
    unfold lowerResolvedCall? at h ⊢
    simp only [pure, Except.pure] at h ⊢
    cases h
    refine ⟨(internInst_worklist_step st _ hd).1, ?_⟩
    rw [(internInst_worklist_step st _ hd).2]
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    unfold lowerResolvedCall? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨calleeName, byValRawRecvTy?, st1⟩, hdyn, h⟩ := except_bind_ok h
    have hdW := internDynDispatchTrampoline?_worklist_step T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st1 calleeName byValRawRecvTy? hd hdyn
    rw [hdW.2]; dsimp only [bind, Except.bind]
    cases byValRawRecvTy? with
    | none =>
      dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢
      have h' := except_pure_ok_eq h; cases h'
      exact ⟨hdW.1, rfl⟩
    | some rawRecvTy =>
      cases mArgs0 with
      | nil =>
        simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        cases h
      | cons a rest =>
        cases a with
        | ByValue _ =>
          simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          cases h
        | InPlace recvPlace =>
          dsimp only [bind, Except.bind, pure, Except.pure] at h ⊢
          have h' := except_pure_ok_eq h; cases h'
          exact ⟨hdW.1, rfl⟩
  | builtinCopyClone isCloneFrom rSelf =>
    unfold lowerResolvedCall? at h ⊢; dsimp only at h ⊢
    cases h
    have hbW := internBuiltinCopyClone?_worklist_step isCloneFrom rSelf st hd
    refine ⟨hbW.1, ?_⟩
    rw [show (internBuiltinCopyClone? isCloneFrom rSelf (withWlHead hd st)).1 =
      (internBuiltinCopyClone? isCloneFrom rSelf st).1 by rw [hbW.2]]
    rw [show (internBuiltinCopyClone? isCloneFrom rSelf (withWlHead hd st)).2 =
      withWlHead hd (internBuiltinCopyClone? isCloneFrom rSelf st).2 by rw [hbW.2]]
    rfl
  | staticGlobalGetter gid gTy =>
    unfold lowerResolvedCall? at h ⊢; dsimp only at h ⊢
    cases h
    have hsW := internStaticGlobalGetter?_worklist_step gid gTy st hd
    refine ⟨hsW.1, ?_⟩
    rw [show (internStaticGlobalGetter? gid gTy (withWlHead hd st)).1 =
      (internStaticGlobalGetter? gid gTy st).1 by rw [hsW.2]]
    rw [show (internStaticGlobalGetter? gid gTy (withWlHead hd st)).2 =
      withWlHead hd (internStaticGlobalGetter? gid gTy st).2 by rw [hsW.2]]
    rfl
  | staticInitAddr gid =>
    unfold lowerResolvedCall? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨calleeName, st1⟩, hi, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hiW := internStaticInitAddr?_worklist_step T bundle gid inStaticInit st st1 calleeName hd hi
    refine ⟨hiW.1, ?_⟩
    rw [hiW.2]; rfl

private theorem lowerTerm?_worklist_step (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (term : PolyTerminator) (st st' : MonoState) (mt : Terminator)
    (promotedSubs : List (Nat × GlobalName × Ty)) (inStaticInit : Bool)
    (noRetagLocals : Std.HashSet Nat) (cyclicGids : List Nat) {cyclicGraph?}
    (localTrees : List (Nat × PointeeOnlyTree))
    (hd : MonoKey × FnName)
    (h : lowerTerm? T bundle env term st promotedSubs inStaticInit noRetagLocals cyclicGids cyclicGraph? localTrees = .ok (mt, st')) :
    WorklistStepInv st st' ∧
    lowerTerm? T bundle env term (withWlHead hd st) promotedSubs inStaticInit noRetagLocals cyclicGids cyclicGraph? localTrees =
      .ok (mt, withWlHead hd st') := by
  cases term with
  | Goto _ | Unreachable | Return | StopUnwind _ | ResumeUnwind =>
    unfold lowerTerm? at h ⊢; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
  | Drop _ _ _ _ _ _ _ _ =>
    unfold lowerTerm? at h; cases h
  | Switch val _ _ =>
    unfold lowerTerm? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mVal, st1⟩, hl, h⟩ := except_bind_ok h
    obtain ⟨cmap, hfor, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw := lowerValue?_worklist_step T bundle env val st st1 mVal promotedSubs noRetagLocals localTrees hd hl
    refine ⟨hw.1, ?_⟩
    rw [hw.2]; dsimp only [bind, Except.bind]
    erw [hfor]; rfl
  | Intrinsic _ args ret _ =>
    unfold lowerTerm? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mArgs, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw1 := lowerValueList?_worklist_step T bundle env args st st1 mArgs promotedSubs noRetagLocals localTrees hd hl1
    have hw2 := lowerPlace?_worklist_step T bundle env ret st1 st2 mRet promotedSubs noRetagLocals localTrees hd hl2
    refine ⟨WorklistStepInv.trans hw1.1 hw2.1, ?_⟩
    rw [hw1.2]; dsimp only [bind, Except.bind]
    rw [hw2.2]; rfl
  | Call callee cc args ret nextOpt unwindOpt =>
    unfold lowerTerm? at h ⊢; dsimp only at h ⊢
    obtain ⟨rc, hrc, h⟩ := except_bind_ok h
    rw [hrc]; simp only [bind, Except.bind] at h ⊢
    cases rc with
    | noopDestruct =>
      cases nextOpt <;> (cases h; exact ⟨WorklistStepInv.refl st, rfl⟩)
    | mono _ | dynDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ | builtinCopyClone _ _
    | staticGlobalGetter _ _ | staticInitAddr _ =>
      all_goals
        (dsimp only at h ⊢
         obtain ⟨⟨mArgs0, mRet, st1⟩, hl, h⟩ := except_bind_ok h
         have hlW := lowerArgsAndRet?_worklist_step T bundle env args ret st st1 mArgs0 mRet
           promotedSubs noRetagLocals localTrees hd hl
         have hrcW := lowerResolvedCall?_worklist_step T bundle _ cc mArgs0 mRet
           (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩))
           st1 st' mt inStaticInit _ cyclicGids (cyclicGraph? := cyclicGraph?) hd h
         refine ⟨WorklistStepInv.trans hlW.1 hrcW.1, ?_⟩
         rw [hlW.2]; dsimp only [bind, Except.bind]
         exact hrcW.2)
  | CallIndirect fnVal _ args ret _ _ =>
    unfold lowerTerm? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mFnVal, st1⟩, hl1, h⟩ := except_bind_ok h
    obtain ⟨⟨mArgs, mRet, st2⟩, hl2, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw1 := lowerValue?_worklist_step T bundle env fnVal st st1 mFnVal promotedSubs noRetagLocals localTrees hd hl1
    have hw2 := lowerArgsAndRet?_worklist_step T bundle env args ret st1 st2 mArgs mRet
      promotedSubs noRetagLocals localTrees hd hl2
    refine ⟨WorklistStepInv.trans hw1.1 hw2.1, ?_⟩
    rw [hw1.2]; dsimp only [bind, Except.bind]
    rw [hw2.2]; rfl
  | StartUnwind payload _ =>
    unfold lowerTerm? at h ⊢; dsimp only at h ⊢
    obtain ⟨⟨mPay, st1⟩, hl, h⟩ := except_bind_ok h
    have h' := except_pure_ok_eq h; cases h'
    have hw := lowerValue?_worklist_step T bundle env payload st st1 mPay promotedSubs noRetagLocals localTrees hd hl
    refine ⟨hw.1, ?_⟩
    rw [hw.2]; rfl

private theorem wl_ok_pair {fn0 fn1 fn : Function} {st s0 s1 s' : MonoState} {hd : MonoKey × FnName}
    (h : (Except.ok (fn0, s0) : Except String (Function × MonoState)) = Except.ok (fn, s'))
    (hfn : fn0 = fn1)
    (hwl : WorklistStepInv st s0 ∧ s1 = withWlHead hd s0) :
    WorklistStepInv st s' ∧ (Except.ok (fn1, s1) : Except String (Function × MonoState)) = Except.ok (fn, withWlHead hd s') := by
  have h1 := Prod.mk.inj (Except.ok.inj h)
  cases h1.2
  exact ⟨hwl.1, congrArg Except.ok (Prod.ext (hfn.symm.trans h1.1) hwl.2)⟩

private theorem condAddWarning_wl {s0 s1 s1w : MonoState} (c : Bool) (msg : String) (hd : MonoKey × FnName)
    (h : WorklistStepInv s0 s1 ∧ s1w = withWlHead hd s1) :
    WorklistStepInv s0 (if c then addWarning s1 msg else s1) ∧
    (if c then addWarning s1w msg else s1w) = withWlHead hd (if c then addWarning s1 msg else s1) := by
  by_cases hc : c
  · simp only [hc]; exact addWarning_wl_compose msg hd h
  · simp only [hc]; exact h

private theorem except_bind_wl_congr {α β : Type} {P : Prop} {x : Except String α} {k : α → Except String β}
    {a : α} {r : Except String β} (hx : x = .ok a) (hgoal : P ∧ k a = r) : P ∧ (x >>= k) = r :=
  ⟨hgoal.1, by rw [hx]; exact hgoal.2⟩

private theorem specialOp_needsDrop_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = true)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap sop (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateSpecialOp? at h ⊢; dsimp only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  rw [hargs]; simp only [bind, Except.bind] at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some retTy =>
    try rw [hret] at h
    dsimp only at h ⊢
    simp only [pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
    by_cases hisv : (sop == "is_val_statically_known") = true
    · simp only [hisv, ↓reduceIte] at h ⊢
      exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
    have hisvF : (sop == "is_val_statically_known") = false := Bool.eq_false_iff.mpr hisv
    simp only [hisvF, hnd, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hta : key.env.tyArgs.head? with
    | none => (try rw [hta] at h); cases h
    | some tyArg =>
      (try rw [hta] at h); (try rw [hta]); dsimp only at h ⊢
      cases hx : ((if sop.startsWith "needs_drop:" = true then (sop.drop 11).toNat? else none).bind
          fun x => key.env.traitArgs[x]?) with
      | none =>
        (try rw [hx] at h); (try rw [hx]); dsimp only at h ⊢
        by_cases hnd2 : (!tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty) = true
        · simp only [hnd2, ↓reduceIte] at h ⊢; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
        · simp only [hnd2, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | some dRef =>
        (try rw [hx] at h); (try rw [hx]); dsimp only at h ⊢
        cases hdr : destructRefNeedsDrop? T bundle dRef with
        | ok b => (try rw [hdr] at h); (try rw [hdr]); dsimp only at h ⊢; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
        | error err =>
          (try rw [hdr] at h); (try rw [hdr]); dsimp only at h ⊢
          cases dRef
          case Builtin _ _ _ =>
            dsimp only at h ⊢
            by_cases hnd2 : (!tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty) = true
            · simp only [hnd2, ↓reduceIte] at h ⊢; cases h; exact ⟨WorklistStepInv.refl st, rfl⟩
            · simp only [hnd2, Bool.false_eq_true, ↓reduceIte] at h; cases h
          all_goals cases h

private theorem specialOp_zeroValid_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("assert_zero_valid" : String) == "needs_drop" || ("assert_zero_valid" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "assert_zero_valid" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "assert_zero_valid" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateSpecialOp? at h ⊢; dsimp only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  rw [hargs]; simp only [bind, Except.bind] at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some retTy =>
    try rw [hret] at h
    dsimp only at h ⊢
    simp only [pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
    rw [hnd] at h ⊢
    simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hta : key.env.tyArgs.head? with
    | none => try rw [hta] at h; dsimp only at h; cases h
    | some tyArg =>
      try rw [hta] at h; try rw [hta]
      dsimp only at h ⊢
      by_cases hpo : tyArg.isPointeeOnly = true
      · simp only [hpo, ↓reduceIte] at h; cases h
      · simp only [hpo] at h ⊢
        cases hzv : tyMightPermitZeroInitWithTree (Target.ptrSize T).bytes tyArg.ty tyArg.nicheTree with
        | none => try rw [hzv] at h; dsimp only at h; cases h
        | some zv =>
          try rw [hzv] at h; try rw [hzv]
          dsimp only at h ⊢
          have h' := except_pure_ok_eq h; cases h'
          exact ⟨WorklistStepInv.refl st, rfl⟩

private theorem specialOp_inhabited_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("assert_inhabited" : String) == "needs_drop" || ("assert_inhabited" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "assert_inhabited" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "assert_inhabited" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateSpecialOp? at h ⊢; dsimp only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  rw [hargs]; simp only [bind, Except.bind] at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some retTy =>
    try rw [hret] at h
    dsimp only at h ⊢
    simp only [pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
    rw [hnd] at h ⊢
    simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hta : key.env.tyArgs.head? with
    | none => try rw [hta] at h; dsimp only at h; cases h
    | some tyArg =>
      try rw [hta] at h; try rw [hta]
      dsimp only at h ⊢
      by_cases hpo : tyArg.isPointeeOnly = true
      · simp only [hpo, ↓reduceIte] at h; cases h
      · simp only [hpo] at h ⊢
        have h' := except_pure_ok_eq h; cases h'
        exact ⟨WorklistStepInv.refl st, rfl⟩

private theorem specialOp_fence_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:fence" : String) == "needs_drop" || ("atomic:fence" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:fence" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:fence" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateSpecialOp? at h ⊢; dsimp only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  rw [hargs]; simp only [bind, Except.bind] at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some retTy =>
    try rw [hret] at h
    dsimp only at h ⊢
    simp only [pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
    rw [hnd] at h ⊢
    simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases hk : key.env.constArgs with _ | ⟨ord, _ | _⟩
    · try rw [hk] at h; try rw [hk]
      dsimp only at h ⊢
      exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
    · try rw [hk] at h; try rw [hk]
      dsimp only at h ⊢
      by_cases hord : (!(ord == 1 || ord == 2 || ord == 3 || ord == 4)) = true
      · simp only [hord, ↓reduceIte] at h; cases h
      · simp only [hord] at h ⊢
        exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
    · try rw [hk] at h
      dsimp only at h; cases h

private theorem except_not_ptr_bind_ok {α : Type} {ty : Ty} {err : String} {k : Except String α} {r : α}
    (h : (match ty with | Ty.Ptr _ => Except.error err | _ => k) = Except.ok r) :
    (∀ p, ty ≠ Ty.Ptr p) ∧ k = Except.ok r := by
  cases ty
  case Ptr => cases h
  all_goals exact ⟨(fun _ heq => nomatch heq), h⟩

private theorem specialOp_load_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:load" : String) == "needs_drop" || ("atomic:load" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:load" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:load" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateSpecialOp? at h ⊢; dsimp (config := { zeta := false }) only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hargs
  dsimp only at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; cases h
  | some retTy =>
    (try rw [hret] at h); (try rw [hret])
    dsimp only at h ⊢
    rw [hnd] at h ⊢
    simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases hargsLen : pfun.args with _ | ⟨_, _ | _⟩
    all_goals (
      (try rw [hargsLen] at h)
      (try rw [hargsLen])
      (try simp only [List.map_nil, List.map_cons] at h ⊢)
      (try dsimp only at h ⊢))
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · rcases hk : key.env.constArgs with _ | ⟨ord, _ | ⟨vol, _ | _⟩⟩
      all_goals (
        (try rw [hk] at h)
        (try rw [hk])
        (try simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢)
        (try dsimp only at h ⊢))
      · by_cases hty : (!isAtomicScalarOrThinPtrTy retTy) = true
        · simp only [hty, ↓reduceIte] at h; cases h
        · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hsz : checkAtomicSize? T retTy "atomic_load" with
          | error _ => rw [hsz] at h; cases h
          | ok _ =>
            (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
            exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
      · by_cases hord : (!(ord == 0 || ord == 2 || ord == 4)) = true
        · simp only [hord, ↓reduceIte] at h; cases h
        · simp only [hord, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hweak : (ord != 4) = true
          · simp only [hweak, ↓reduceIte] at h ⊢
            by_cases hty : (!isAtomicScalarOrThinPtrTy retTy) = true
            · simp only [hty, ↓reduceIte] at h; cases h
            · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hsz : checkAtomicSize? T retTy "atomic_load" with
              | error _ => rw [hsz] at h; cases h
              | ok _ =>
                (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
          · simp only [hweak, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hty : (!isAtomicScalarOrThinPtrTy retTy) = true
            · simp only [hty, ↓reduceIte] at h; cases h
            · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hsz : checkAtomicSize? T retTy "atomic_load" with
              | error _ => rw [hsz] at h; cases h
              | ok _ =>
                (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
      · by_cases hord : (!(ord == 0 || ord == 2 || ord == 4)) = true
        · simp only [hord, ↓reduceIte] at h; cases h
        · simp only [hord, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hvol : (vol != 0) = true
          · simp only [hvol, ↓reduceIte] at h; cases h
          · simp only [hvol, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hweak : (ord != 4) = true
            · simp only [hweak, ↓reduceIte] at h ⊢
              by_cases hty : (!isAtomicScalarOrThinPtrTy retTy) = true
              · simp only [hty, ↓reduceIte] at h; cases h
              · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hsz : checkAtomicSize? T retTy "atomic_load" with
                | error _ => rw [hsz] at h; cases h
                | ok _ =>
                  (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                  exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
            · simp only [hweak, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hty : (!isAtomicScalarOrThinPtrTy retTy) = true
              · simp only [hty, ↓reduceIte] at h; cases h
              · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hsz : checkAtomicSize? T retTy "atomic_load" with
                | error _ => rw [hsz] at h; cases h
                | ok _ =>
                  (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                  exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
      · cases h
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h

private theorem specialOp_store_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:store" : String) == "needs_drop" || ("atomic:store" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:store" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:store" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateSpecialOp? at h ⊢; dsimp (config := { zeta := false }) only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hargs
  dsimp only at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; cases h
  | some retTy =>
    (try rw [hret] at h); (try rw [hret])
    dsimp only at h ⊢
    rw [hnd] at h ⊢
    simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases hargsLen : pfun.args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
    all_goals (
      (try rw [hargsLen] at h)
      (try rw [hargsLen])
      (try simp only [List.map_nil, List.map_cons] at h ⊢)
      (try dsimp only at h ⊢))
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · rcases hat : argTys with _ | ⟨_, _ | ⟨valTy, _ | _⟩⟩
      all_goals ((try rw [hat] at h); (try dsimp only at h ⊢))
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · rcases hk : key.env.constArgs with _ | ⟨ord, _ | ⟨vol, _ | _⟩⟩
        all_goals (
          (try rw [hk] at h)
          (try rw [hk])
          (try simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢)
          (try dsimp only at h ⊢))
        · by_cases hty : (!isAtomicScalarOrThinPtrTy valTy) = true
          · simp only [hty, ↓reduceIte] at h; cases h
          · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hsz : checkAtomicSize? T valTy "atomic_store" with
            | error _ => rw [hsz] at h; cases h
            | ok _ =>
              (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
              exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
        · by_cases hord : (!(ord == 0 || ord == 1 || ord == 4)) = true
          · simp only [hord, ↓reduceIte] at h; cases h
          · simp only [hord, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hweak : (ord != 4) = true
            · simp only [hweak, ↓reduceIte] at h ⊢
              by_cases hty : (!isAtomicScalarOrThinPtrTy valTy) = true
              · simp only [hty, ↓reduceIte] at h; cases h
              · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hsz : checkAtomicSize? T valTy "atomic_store" with
                | error _ => rw [hsz] at h; cases h
                | ok _ =>
                  (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                  exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
            · simp only [hweak, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hty : (!isAtomicScalarOrThinPtrTy valTy) = true
              · simp only [hty, ↓reduceIte] at h; cases h
              · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hsz : checkAtomicSize? T valTy "atomic_store" with
                | error _ => rw [hsz] at h; cases h
                | ok _ =>
                  (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                  exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
        · by_cases hord : (!(ord == 0 || ord == 1 || ord == 4)) = true
          · simp only [hord, ↓reduceIte] at h; cases h
          · simp only [hord, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hvol : (vol != 0) = true
            · simp only [hvol, ↓reduceIte] at h; cases h
            · simp only [hvol, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hweak : (ord != 4) = true
              · simp only [hweak, ↓reduceIte] at h ⊢
                by_cases hty : (!isAtomicScalarOrThinPtrTy valTy) = true
                · simp only [hty, ↓reduceIte] at h; cases h
                · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hsz : checkAtomicSize? T valTy "atomic_store" with
                  | error _ => rw [hsz] at h; cases h
                  | ok _ =>
                    (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                    exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
              · simp only [hweak, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hty : (!isAtomicScalarOrThinPtrTy valTy) = true
                · simp only [hty, ↓reduceIte] at h; cases h
                · simp only [hty, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hsz : checkAtomicSize? T valTy "atomic_store" with
                  | error _ => rw [hsz] at h; cases h
                  | ok _ =>
                    (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                    exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
        · cases h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h

local macro "prove_atomic_rmw_wl" T:term "," pfun:term "," key:term "," localsMap:term "," st:term "," hd:term : tactic => `(tactic| (
  intro hnd h
  unfold instantiateSpecialOp? at h ⊢; dsimp (config := { zeta := false }) only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hargs
  dsimp only at h ⊢
  cases hret : ($localsMap).get { raw := mkName ($pfun).ret } with
  | none => rw [hret] at h; cases h
  | some retTy =>
    (try rw [hret] at h); (try rw [hret])
    dsimp only at h ⊢
    rw [hnd] at h ⊢
    simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rcases hargsLen : ($pfun).args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
    all_goals (
      (try rw [hargsLen] at h)
      (try rw [hargsLen])
      (try simp only [List.map_nil, List.map_cons] at h ⊢)
      (try dsimp only at h ⊢))
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · rcases hat : argTys with _ | ⟨_, _ | ⟨valTy, _ | _⟩⟩
      all_goals ((try rw [hat] at h); (try dsimp only at h ⊢))
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · rcases hk : ($key).env.constArgs with _ | ⟨ord, _ | _⟩
        all_goals (
          (try rw [hk] at h)
          (try rw [hk])
          (try simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢)
          (try dsimp only at h ⊢))
        · obtain ⟨hnotPtr, hBody⟩ := except_not_ptr_bind_ok h
          cases valTy with
          | Int ity =>
            cases hsz : checkAtomicSize? $T _ _ with
            | error _ => rw [hsz] at hBody; cases hBody
            | ok _ =>
              (try rw [hsz] at hBody); (try rw [hsz]); dsimp only at hBody ⊢
              by_cases hne : (retTy != Ty.Int ity) = true
              · simp only [hne, ↓reduceIte] at hBody; cases hBody
              · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                cases retTy
                case Ptr p => exact absurd rfl (hnotPtr p)
                all_goals exact wl_ok_pair hBody rfl (addWarning_wl_compose _ $hd ⟨WorklistStepInv.refl $st, rfl⟩)
          | _ => all_goals cases hBody
        · by_cases hord : (!(0 ≤ ord && ord ≤ 4)) = true
          · simp only [hord, ↓reduceIte] at h; cases h
          · simp only [hord, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hweak : (ord != 4) = true
            · simp only [hweak, ↓reduceIte] at h ⊢
              obtain ⟨hnotPtr, hBody⟩ := except_not_ptr_bind_ok h
              cases valTy with
              | Int ity =>
                cases hsz : checkAtomicSize? $T _ _ with
                | error _ => rw [hsz] at hBody; cases hBody
                | ok _ =>
                  (try rw [hsz] at hBody); (try rw [hsz]); dsimp only at hBody ⊢
                  by_cases hne : (retTy != Ty.Int ity) = true
                  · simp only [hne, ↓reduceIte] at hBody; cases hBody
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                    cases retTy
                    case Ptr p => exact absurd rfl (hnotPtr p)
                    all_goals exact wl_ok_pair hBody rfl (addWarning_wl_compose _ $hd (addWarning_wl_compose _ $hd ⟨WorklistStepInv.refl $st, rfl⟩))
              | _ => all_goals cases hBody
            · simp only [hweak, Bool.false_eq_true, ↓reduceIte] at h ⊢
              obtain ⟨hnotPtr, hBody⟩ := except_not_ptr_bind_ok h
              cases valTy with
              | Int ity =>
                cases hsz : checkAtomicSize? $T _ _ with
                | error _ => rw [hsz] at hBody; cases hBody
                | ok _ =>
                  (try rw [hsz] at hBody); (try rw [hsz]); dsimp only at hBody ⊢
                  by_cases hne : (retTy != Ty.Int ity) = true
                  · simp only [hne, ↓reduceIte] at hBody; cases hBody
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hBody ⊢
                    cases retTy
                    case Ptr p => exact absurd rfl (hnotPtr p)
                    all_goals exact wl_ok_pair hBody rfl (addWarning_wl_compose _ $hd ⟨WorklistStepInv.refl $st, rfl⟩)
              | _ => all_goals cases hBody
        · cases h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
    · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h))

private theorem specialOp_xadd_single_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:xadd" : String) == "needs_drop" || ("atomic:xadd" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:xadd" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:xadd" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  revert hnd h; prove_atomic_rmw_wl T, pfun, key, localsMap, st, hd

private theorem specialOp_xsub_single_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:xsub" : String) == "needs_drop" || ("atomic:xsub" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:xsub" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:xsub" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  revert hnd h; prove_atomic_rmw_wl T, pfun, key, localsMap, st, hd

private theorem specialOp_xadd_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String)
    (hsop : sop = "atomic:xadd" ∨ sop = "atomic:xsub")
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap sop (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  rcases hsop with rfl | rfl
  · exact specialOp_xadd_single_wl T bundle pfun key localsMap st st' fn hd hnd h
  · exact specialOp_xsub_single_wl T bundle pfun key localsMap st st' fn hd hnd h

private theorem specialOp_xchg_single_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:xchg" : String) == "needs_drop" || ("atomic:xchg" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:xchg" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:xchg" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  revert hnd h; prove_atomic_rmw_wl T, pfun, key, localsMap, st, hd

private theorem specialOp_or_single_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:or" : String) == "needs_drop" || ("atomic:or" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:or" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:or" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  revert hnd h; prove_atomic_rmw_wl T, pfun, key, localsMap, st, hd

private theorem specialOp_and_single_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:and" : String) == "needs_drop" || ("atomic:and" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:and" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:and" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  revert hnd h; prove_atomic_rmw_wl T, pfun, key, localsMap, st, hd

private theorem specialOp_xor_single_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (("atomic:xor" : String) == "needs_drop" || ("atomic:xor" : String).startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "atomic:xor" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "atomic:xor" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  revert hnd h; prove_atomic_rmw_wl T, pfun, key, localsMap, st, hd

private theorem specialOp_xchg_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String)
    (hsop : sop = "atomic:xchg" ∨ sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor")
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap sop (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  rcases hsop with rfl | rfl | rfl | rfl
  · exact specialOp_xchg_single_wl T bundle pfun key localsMap st st' fn hd hnd h
  · exact specialOp_or_single_wl T bundle pfun key localsMap st st' fn hd hnd h
  · exact specialOp_and_single_wl T bundle pfun key localsMap st st' fn hd hnd h
  · exact specialOp_xor_single_wl T bundle pfun key localsMap st st' fn hd hnd h

private theorem specialOp_cxchg_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String)
    (hsop : sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak")
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = false)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap sop (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  rcases hsop with rfl | rfl <;> (
    unfold instantiateSpecialOp? at h ⊢; dsimp (config := { zeta := false }) only at h ⊢
    obtain ⟨_, hchk, h⟩ := except_bind_ok h
    apply except_bind_wl_congr hchk
    obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
    apply except_bind_wl_congr hargs
    dsimp only at h ⊢
    cases hret : localsMap.get { raw := mkName pfun.ret } with
    | none => rw [hret] at h; cases h
    | some retTy =>
      (try rw [hret] at h); (try rw [hret])
      dsimp only at h ⊢
      rw [hnd] at h ⊢
      simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      (try simp only [String.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h ⊢)
      rcases hargsLen : pfun.args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      all_goals (
        (try rw [hargsLen] at h)
        (try rw [hargsLen])
        (try simp only [List.map_nil, List.map_cons] at h ⊢)
        (try dsimp only at h ⊢))
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · rcases hat : argTys with _ | ⟨_, _ | ⟨valTy, _ | ⟨_, _ | _⟩⟩⟩
        all_goals ((try rw [hat] at h); (try dsimp only at h ⊢))
        · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
        · rcases hk : key.env.constArgs with _ | ⟨succ, _ | ⟨fail, _ | _⟩⟩
          all_goals (
            (try rw [hk] at h)
            (try rw [hk])
            (try simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢)
            (try dsimp only at h ⊢))
          · cases valTy with
            | Int _ =>
              cases hsz : checkAtomicSize? T _ _ with
              | error _ => rw [hsz] at h; cases h
              | ok _ =>
                (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                first
                  | exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
                  | exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
            | _ => all_goals cases h
          · cases h
          · by_cases hord : (!(0 ≤ succ && succ ≤ 4) || !(fail == 0 || fail == 2 || fail == 4)) = true
            · simp only [hord, ↓reduceIte] at h; cases h
            · simp only [hord, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hweak : (succ != 4 || fail != 4) = true
              · simp only [hweak, ↓reduceIte] at h ⊢
                cases valTy with
                | Int _ =>
                  cases hsz : checkAtomicSize? T _ _ with
                  | error _ => rw [hsz] at h; cases h
                  | ok _ =>
                    (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                    first
                      | exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
                      | exact wl_ok_pair h rfl (addWarning_wl_compose _ hd (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩))
                | _ => all_goals cases h
              · simp only [hweak, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases valTy with
                | Int _ =>
                  cases hsz : checkAtomicSize? T _ _ with
                  | error _ => rw [hsz] at h; cases h
                  | ok _ =>
                    (try rw [hsz] at h); (try rw [hsz]); dsimp only at h ⊢
                    first
                      | exact wl_ok_pair h rfl ⟨WorklistStepInv.refl st, rfl⟩
                      | exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)
                | _ => all_goals cases h
          · cases h
        · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
      · simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h)

private theorem ite_true_eq_true {α : Type} {a b : α} :
    (if (true = true) then a else b) = a := by simp

private theorem ite_false_eq_true {α : Type} {a b : α} :
    (if (false = true) then a else b) = b := by
  simp

private theorem specialOp_isValStaticallyKnown_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiateSpecialOp? T bundle pfun key localsMap "is_val_statically_known" st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap "is_val_statically_known" (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateSpecialOp? at h ⊢; dsimp only at h ⊢
  obtain ⟨_, hchk, h⟩ := except_bind_ok h
  apply except_bind_wl_congr hchk
  obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
  rw [hargs]; simp only [bind, Except.bind] at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some retTy =>
    try rw [hret] at h
    dsimp only at h ⊢
    simp only [pure, Except.pure, String.reduceBEq, ↓reduceIte] at h ⊢
    exact wl_ok_pair h rfl (addWarning_wl_compose _ hd ⟨WorklistStepInv.refl st, rfl⟩)

private theorem instantiateSpecialOp?_worklist_step (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateSpecialOp? T bundle pfun key localsMap sop (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  by_cases hs0 : sop = "is_val_statically_known"
  · subst hs0; exact specialOp_isValStaticallyKnown_wl T bundle pfun key localsMap st st' fn hd h
  · have hisvF : (sop == "is_val_statically_known") = false :=
      Bool.eq_false_iff.mpr (fun hbeq => hs0 (beq_iff_eq.mp hbeq))
    by_cases hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = true
    · exact specialOp_needsDrop_wl T bundle pfun key localsMap sop st st' fn hd hnd h
    · have hndF : (sop == "needs_drop" || sop.startsWith "needs_drop:") = false := Bool.eq_false_iff.mpr hnd
      by_cases hs1 : sop = "assert_zero_valid"
      · subst hs1; exact specialOp_zeroValid_wl T bundle pfun key localsMap st st' fn hd hndF h
      · by_cases hs2 : sop = "assert_inhabited"
        · subst hs2; exact specialOp_inhabited_wl T bundle pfun key localsMap st st' fn hd hndF h
        · by_cases hs3 : sop = "atomic:fence"
          · subst hs3; exact specialOp_fence_wl T bundle pfun key localsMap st st' fn hd hndF h
          · by_cases hs4 : sop = "atomic:load"
            · subst hs4; exact specialOp_load_wl T bundle pfun key localsMap st st' fn hd hndF h
            · by_cases hs5 : sop = "atomic:store"
              · subst hs5; exact specialOp_store_wl T bundle pfun key localsMap st st' fn hd hndF h
              · by_cases hs6 : sop = "atomic:xadd" ∨ sop = "atomic:xsub"
                · exact specialOp_xadd_wl T bundle pfun key localsMap sop hs6 st st' fn hd hndF h
                · by_cases hs7 : sop = "atomic:xchg" ∨ sop = "atomic:or" ∨ sop = "atomic:and" ∨ sop = "atomic:xor"
                  · exact specialOp_xchg_wl T bundle pfun key localsMap sop hs7 st st' fn hd hndF h
                  · by_cases hs8 : sop = "atomic:cxchg" ∨ sop = "atomic:cxchgweak"
                    · exact specialOp_cxchg_wl T bundle pfun key localsMap sop hs8 st st' fn hd hndF h
                    · unfold instantiateSpecialOp? at h; dsimp only at h
                      obtain ⟨_, _, h⟩ := except_bind_ok h
                      obtain ⟨argTys, hargs, h⟩ := except_bind_ok h
                      cases hret : localsMap.get { raw := mkName pfun.ret } with
                      | none => rw [hret] at h; cases h
                      | some retTy =>
                        rw [hret] at h; dsimp only at h
                        rw [hisvF, ite_false_eq_true, hndF, ite_false_eq_true] at h
                        split at h <;> first
                          | cases h
                          | exact absurd rfl hs0
                          | exact absurd rfl hs1
                          | exact absurd rfl hs2
                          | exact absurd rfl hs3
                          | exact absurd rfl hs4
                          | exact absurd rfl hs5
                          | exact absurd (Or.inl rfl) hs6
                          | exact absurd (Or.inr rfl) hs6
                          | exact absurd (Or.inl rfl) hs7
                          | exact absurd (Or.inr (Or.inl rfl)) hs7
                          | exact absurd (Or.inr (Or.inr (Or.inl rfl))) hs7
                          | exact absurd (Or.inr (Or.inr (Or.inr rfl))) hs7
                          | exact absurd (Or.inl rfl) hs8
                          | exact absurd (Or.inr rfl) hs8

private theorem constInitCache_tail_wl (key : MonoKey) (sz : Size) (al : Align)
    (st st' : MonoState) (r1 r2 r3 : GlobalName) (hd : MonoKey × FnName)
    (h : ((match List.find? (fun p => p.1 == (key.funId, key.env)) (ensureStaticInitLock st).2.constInitCaches with
        | some (_, retBufName, flagName) => Except.ok (retBufName, flagName, (ensureStaticInitLock st).1, (ensureStaticInitLock st).2)
        | none => Except.ok (⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩,
            ⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩,
            (ensureStaticInitLock st).1,
            { (ensureStaticInitLock st).2 with
              nextPromotedGlobalId := (ensureStaticInitLock st).2.nextPromotedGlobalId + 1 + 1
              constInitCaches := ((key.funId, key.env), ⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩,
                ⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩) :: (ensureStaticInitLock st).2.constInitCaches
              promotedGlobals := (⟨mkName (ensureStaticInitLock st).2.nextPromotedGlobalId⟩,
                  { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ::
                (⟨mkName ((ensureStaticInitLock st).2.nextPromotedGlobalId + 1)⟩,
                  { bytes := [some 0], relocations := [], align := Align.ONE }) ::
                (ensureStaticInitLock st).2.promotedGlobals })) : Except String (GlobalName × GlobalName × GlobalName × MonoState)) = .ok (r1, r2, r3, st')) :
    WorklistStepInv st st' ∧
    ((match List.find? (fun p => p.1 == (key.funId, key.env)) (ensureStaticInitLock (withWlHead hd st)).2.constInitCaches with
      | some (_, retBufName, flagName) => Except.ok (retBufName, flagName, (ensureStaticInitLock (withWlHead hd st)).1, (ensureStaticInitLock (withWlHead hd st)).2)
      | none => Except.ok (⟨mkName (ensureStaticInitLock (withWlHead hd st)).2.nextPromotedGlobalId⟩,
          ⟨mkName ((ensureStaticInitLock (withWlHead hd st)).2.nextPromotedGlobalId + 1)⟩,
          (ensureStaticInitLock (withWlHead hd st)).1,
          { (ensureStaticInitLock (withWlHead hd st)).2 with
            nextPromotedGlobalId := (ensureStaticInitLock (withWlHead hd st)).2.nextPromotedGlobalId + 1 + 1
            constInitCaches := ((key.funId, key.env), ⟨mkName (ensureStaticInitLock (withWlHead hd st)).2.nextPromotedGlobalId⟩,
              ⟨mkName ((ensureStaticInitLock (withWlHead hd st)).2.nextPromotedGlobalId + 1)⟩) :: (ensureStaticInitLock (withWlHead hd st)).2.constInitCaches
            promotedGlobals := (⟨mkName (ensureStaticInitLock (withWlHead hd st)).2.nextPromotedGlobalId⟩,
                { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ::
              (⟨mkName ((ensureStaticInitLock (withWlHead hd st)).2.nextPromotedGlobalId + 1)⟩,
                { bytes := [some 0], relocations := [], align := Align.ONE }) ::
              (ensureStaticInitLock (withWlHead hd st)).2.promotedGlobals })) : Except String (GlobalName × GlobalName × GlobalName × MonoState)) = .ok (r1, r2, r3, withWlHead hd st') := by
  have hlock := ensureStaticInitLock_worklist_step st hd
  rw [congrArg Prod.fst hlock.2, congrArg Prod.snd hlock.2]
  cases hc : (ensureStaticInitLock st).2.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) with
  | some p => rw [hc] at h; cases h; exact ⟨hlock.1, rfl⟩
  | none => rw [hc] at h; cases h; exact ⟨WorklistStepInv.trans hlock.1 ⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩

private theorem ensureConstInitCache?_worklist_step (T : Type) [Target T]
    (pfun : PolyFunction) (key : MonoKey) (retTy : Ty)
    (st st' : MonoState) (r1 r2 r3 : GlobalName) (hd : MonoKey × FnName)
    (h : ensureConstInitCache? T pfun key retTy st = .ok (r1, r2, r3, st')) :
    WorklistStepInv st st' ∧
    ensureConstInitCache? T pfun key retTy (withWlHead hd st) = .ok (r1, r2, r3, withWlHead hd st') := by
  unfold ensureConstInitCache? at h ⊢
  dsimp only at h ⊢
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
  cases hargs : pfun.args.isEmpty <;>
    (simp only [hargs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; try (cases h; done))
  cases hlay : retTy.layout? T <;> (rw [hlay] at h; try (cases h; done))
  rename_i lay
  cases lay with
  | Sized sz al =>
    dsimp only at h ⊢
    cases retTy with
    | Ptr pt =>
      cases pt with
      | Ref rk pi =>
        cases rk <;> dsimp only at h ⊢
        · cases hpl : pi.layout <;> (rw [hpl] at h; dsimp only at h ⊢)
          · rename_i psz _
            have h1 := except_ite_throw_ok h
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1.1)]
            exact constInitCache_tail_wl key sz al st st' r1 r2 r3 hd h1.2
          all_goals exact constInitCache_tail_wl key sz al st st' r1 r2 r3 hd h
        · exact constInitCache_tail_wl key sz al st st' r1 r2 r3 hd h
      | _ => dsimp only at h ⊢; exact constInitCache_tail_wl key sz al st st' r1 r2 r3 hd h
    | _ => dsimp only at h ⊢; exact constInitCache_tail_wl key sz al st st' r1 r2 r3 hd h
  | _ => dsimp only at h ⊢; cases h

private theorem pure_internInst_constInit_wl (s : MonoState) (k : MonoKey) (hd : MonoKey × FnName)
    (mkFn : FnName → Function) (fn : Function) (s' : MonoState)
    (h : (pure (mkFn (internInst s k).1, (internInst s k).2) : Except String (Function × MonoState)) = .ok (fn, s')) :
    WorklistStepInv s s' ∧
    (pure (mkFn (internInst (withWlHead hd s) k).1, (internInst (withWlHead hd s) k).2) :
      Except String (Function × MonoState)) = .ok (fn, withWlHead hd s') := by
  have h' := except_pure_ok_eq h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  dsimp only at h1 h2
  subst h1; subst h2
  have hi := internInst_worklist_step s k hd
  refine ⟨hi.1, ?_⟩
  rw [show (internInst (withWlHead hd s) k).1 = (internInst s k).1 by rw [hi.2]]
  rw [show (internInst (withWlHead hd s) k).2 = withWlHead hd (internInst s k).2 by rw [hi.2]]
  rfl

private theorem if_bool_cases {α : Type} {c : Bool} {a b : Except String α} {r : α}
    (h : (if c = true then a else b) = .ok r) :
    (c = true ∧ a = .ok r) ∨ (c = false ∧ b = .ok r) := by
  cases hc : c <;> simp [hc] at h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

private def forInStepWlGoal {Q : Type} (getSt : Q → MonoState) (withHead : Q → Q)
    (s0 : MonoState) (res : Except String (ForInStep Q)) (stp : ForInStep Q) : Prop :=
  match stp with
  | .done q' => WorklistStepInv s0 (getSt q') ∧ res = .ok (.done (withHead q'))
  | .yield q' => WorklistStepInv s0 (getSt q') ∧ res = .ok (.yield (withHead q'))

private theorem list_forIn_wl_gen {α σ : Type} (xs : List α)
    (getSt : σ → MonoState) (withHead : σ → σ)
    (step : α → σ → Except String (ForInStep σ))
    (hStep : ∀ a ∈ xs, ∀ q stp, step a q = .ok stp →
      forInStepWlGoal getSt withHead (getSt q) (step a (withHead q)) stp)
    (q0 qFinal : σ)
    (hRun : ForIn.forIn xs q0 step = .ok qFinal) :
    WorklistStepInv (getSt q0) (getSt qFinal) ∧
    ForIn.forIn xs (withHead q0) step = .ok (withHead qFinal) := by
  induction xs generalizing q0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun ⊢
    subst hRun
    exact ⟨WorklistStepInv.refl _, rfl⟩
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun ⊢
    obtain ⟨stp, hstp, hrest⟩ := except_bind_ok hRun
    have hxs := hStep x (List.mem_cons_self ..) q0 stp hstp
    cases stp with
    | done q1 =>
      dsimp only [forInStepWlGoal] at hxs
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hrest ⊢
      subst hrest
      exact ⟨hinv, rfl⟩
    | yield q1 =>
      dsimp only [forInStepWlGoal] at hxs
      rcases hxs with ⟨hinv, hw⟩
      rw [hw]
      simp only [bind, Except.bind]
      rcases ih (fun a ha => hStep a (List.mem_cons_of_mem _ ha)) q1 hrest with ⟨hinv2, hw2⟩
      exact ⟨WorklistStepInv.trans hinv hinv2, hw2⟩

private theorem disc_places_wl (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (noRetagLocals : Std.HashSet Nat)
    (localTrees : List (Nat × PointeeOnlyTree)) (discPlaces : List PolyPlaceExpr)
    (st0 st1 : MonoState) (mStmts0 mStmts1 : List Statement) (hd : MonoKey × FnName)
    (h : ForIn.forIn discPlaces (st0, mStmts0) (fun dp __s => do
      let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 promotedSubs noRetagLocals localTrees
      return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp])) = .ok (st1, mStmts1)) :
    WorklistStepInv st0 st1 ∧
    ForIn.forIn discPlaces (withWlHead hd st0, mStmts0) (fun dp __s => do
      let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 promotedSubs noRetagLocals localTrees
      return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp])) = .ok (withWlHead hd st1, mStmts1) :=
  list_forIn_worklist_step discPlaces _ hd (fun dp _ q _ stp hstp => by
    dsimp only at hstp ⊢
    obtain ⟨⟨mDp, stD⟩, hlp, hfin⟩ := except_bind_ok hstp
    cases except_pure_ok_eq hfin
    have hlpW := lowerPlace?_worklist_step T bundle env dp q stD mDp promotedSubs noRetagLocals localTrees hd hlp
    refine ⟨hlpW.1, ?_⟩
    rw [hlpW.2]; rfl) st0 st1 mStmts0 mStmts1 h

private theorem except_ok_bind_eq {α β : Type} (x : α) (f : α → Except String β) :
    (Except.bind (Except.ok x) f) = f x := rfl

private theorem bind_except_ok_eq {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem disc_places_bind_wl {R : Type} (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (psub : List (Nat × GlobalName × Ty)) (nr : Std.HashSet Nat)
    (ltrees : List (Nat × PointeeOnlyTree)) (hd : MonoKey × FnName)
    (col : Except String (List PolyPlaceExpr)) (st0 sOut : MonoState) (m0 : List Statement)
    (k1 k2 : MonoState × List Statement → Except String R) (out1 out2 : R)
    (h : (do
      let discPlaces ← col
      let resDp ← ForIn.forIn discPlaces (st0, m0) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      k1 resDp) = .ok out1)
    (hk : ∀ resDp, WorklistStepInv st0 resDp.1 → k1 resDp = .ok out1 →
      WorklistStepInv resDp.1 sOut ∧ k2 (withWlHead hd resDp.1, resDp.2) = .ok out2) :
    WorklistStepInv st0 sOut ∧
    (do
      let discPlaces ← col
      let resDp ← ForIn.forIn discPlaces (withWlHead hd st0, m0) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      k2 resDp) = .ok out2 := by
  obtain ⟨discPlaces, hdisc, h⟩ := except_bind_ok h
  rw [hdisc]; first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  obtain ⟨resDp, hforDp, h⟩ := except_bind_ok h
  have hDpW := disc_places_wl T bundle env psub nr ltrees discPlaces st0 resDp.1 m0 resDp.2 hd hforDp
  rw [hDpW.2]; first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  obtain ⟨hkW, hkEq⟩ := hk resDp hDpW.1 h
  exact ⟨WorklistStepInv.trans hDpW.1 hkW, hkEq⟩

private theorem match_stp_and_imp {Q : Type} {getSt : Q → MonoState} {withHead : Q → Q}
    {s0 s1 : MonoState} {res : Except String (ForInStep Q)} {stp : ForInStep Q}
    (hs : WorklistStepInv s0 s1)
    (h : forInStepWlGoal getSt withHead s1 res stp) :
    forInStepWlGoal getSt withHead s0 res stp := by
  cases stp <;> exact ⟨WorklistStepInv.trans hs h.1, h.2⟩

private theorem disc_places_bind_stp_wl {Q : Type} (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (psub : List (Nat × GlobalName × Ty)) (nr : Std.HashSet Nat)
    (ltrees : List (Nat × PointeeOnlyTree)) (hd : MonoKey × FnName)
    (getSt : Q → MonoState) (withHead : Q → Q) (stp : ForInStep Q)
    (col : Except String (List PolyPlaceExpr)) (st0 : MonoState) (m0 : List Statement)
    (k1 k2 : MonoState × List Statement → Except String (ForInStep Q))
    (h : (do
      let discPlaces ← col
      let resDp ← ForIn.forIn discPlaces (st0, m0) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      k1 resDp) = .ok stp)
    (hk : ∀ resDp, WorklistStepInv st0 resDp.1 → k1 resDp = .ok stp →
      forInStepWlGoal getSt withHead resDp.1 (k2 (withWlHead hd resDp.1, resDp.2)) stp) :
    forInStepWlGoal getSt withHead st0 (do
      let discPlaces ← col
      let resDp ← ForIn.forIn discPlaces (withWlHead hd st0, m0) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      k2 resDp) stp := by
  cases stp with
  | done q' => exact disc_places_bind_wl T bundle env psub nr ltrees hd col st0 (getSt q') m0 k1 k2 (.done q') (.done (withHead q')) h hk
  | yield q' => exact disc_places_bind_wl T bundle env psub nr ltrees hd col st0 (getSt q') m0 k1 k2 (.yield q') (.yield (withHead q')) h hk

private theorem destruct_fun_match_stp_wl {α Q : Type}
    (getSt : Q → MonoState) (withHead : Q → Q) (stp : ForInStep Q) (s0 : MonoState)
    (res : Except String (Option α)) (cond : α → Bool)
    (kE1 kL1 kE2 kL2 : Except String (ForInStep Q))
    (h : (match res with | .ok (some dRef) => if cond dRef then kE1 else kL1 | _ => kL1) = .ok stp)
    (hElide : kE1 = .ok stp → forInStepWlGoal getSt withHead s0 kE2 stp)
    (hLower : kL1 = .ok stp → forInStepWlGoal getSt withHead s0 kL2 stp) :
    forInStepWlGoal getSt withHead s0
      (match res with | .ok (some dRef) => if cond dRef then kE2 else kL2 | _ => kL2) stp := by
  cases stp <;> (
    dsimp only [forInStepWlGoal] at hElide hLower ⊢
    cases res with
    | error _ => exact hLower h
    | ok opt => cases opt with
      | none => exact hLower h
      | some dRef =>
        cases hcd : cond dRef <;> simp only [hcd, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact hLower h
        · exact hElide h)

private theorem option_eq_none_or_some {α : Type} (o : Option α) :
    o = none ∨ ∃ a, o = some a := by
  cases o with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

local macro "close_drop_uw_call_wl" T:term "," bundle:term "," rc:term "," eff:term "," cgids:term "," stPrev:term "," hPlW:ident "," hd:ident "," unwindBlock:term "," hterm:ident : tactic => `(tactic| (
  have hterm_uw := $hterm
  rcases option_eq_none_or_some $unwindBlock with huw | ⟨_u, hu⟩
  · try rw [huw] at hterm_uw
    try rw [huw]
    try dsimp only at hterm_uw ⊢
    try simp only [pure, Except.pure] at hterm_uw ⊢
    try rw [except_pure_bind_eq] at hterm_uw ⊢
    obtain ⟨⟨dropTerm, st2⟩, hrc2, htmp⟩ := except_bind_ok hterm_uw
    have hrcW := lowerResolvedCall?_worklist_step $T $bundle $rc CallingConvention.Rust _ _ _ _ $stPrev st2 dropTerm $eff _ $cgids (cyclicGraph? := _) $hd hrc2
    rw [hrcW.2]
    try dsimp only
    try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
    try simp only [pure, Except.pure] at htmp ⊢
    try rw [except_pure_bind_eq] at htmp ⊢
    cases except_pure_ok_eq htmp
    dsimp only [forInStepWlGoal]
    exact ⟨WorklistStepInv.trans $hPlW hrcW.1, rfl⟩
  · try rw [hu] at hterm_uw
    try rw [hu]
    try dsimp only at hterm_uw ⊢
    try simp only [pure, Except.pure] at hterm_uw ⊢
    try rw [except_pure_bind_eq] at hterm_uw ⊢
    obtain ⟨⟨dropTerm, st2⟩, hrc2, htmp⟩ := except_bind_ok hterm_uw
    have hrcW := lowerResolvedCall?_worklist_step $T $bundle $rc CallingConvention.Rust _ _ _ _ $stPrev st2 dropTerm $eff _ $cgids (cyclicGraph? := _) $hd hrc2
    rw [hrcW.2]
    try dsimp only
    try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
    try simp only [pure, Except.pure] at htmp ⊢
    try rw [except_pure_bind_eq] at htmp ⊢
    cases except_pure_ok_eq htmp
    dsimp only [forInStepWlGoal]
    exact ⟨WorklistStepInv.trans $hPlW hrcW.1, rfl⟩))

local macro "close_drop_no_stage_wl" T:term "," bundle:term "," key:term "," place:term "," rc:term "," psub:term "," eff:term "," nr:term "," cgids:term "," ltrees:term "," hInW:ident "," hd:ident "," stp:ident "," unwindBlock:term "," hterm:ident : tactic => `(tactic| (
  refine match_stp_and_imp $hInW.1 ?_
  apply disc_places_bind_stp_wl $T $bundle ($key).env $psub $nr $ltrees $hd (fun q => q.2.1) (fun q => (q.1, withWlHead $hd q.2.1, q.2.2)) $stp (h := $hterm)
  intro resDp hDpW hterm0
  obtain ⟨mk, hmk, hterm1⟩ := except_bind_ok hterm0
  rw [hmk]
  try dsimp only [bind, Except.bind] at hterm1 ⊢
  try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
  obtain ⟨⟨mPlace, poTree, st1⟩, hlc, hterm2⟩ := except_bind_ok hterm1
  have hlcW := lowerPlaceCore?_worklist_step $T $bundle ($key).env $place resDp.1 st1 mPlace poTree $psub $nr true $ltrees $hd hlc
  rw [hlcW.2]
  try dsimp only
  try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
  have hlcW1 := hlcW.1
  close_drop_uw_call_wl $T, $bundle, $rc, $eff, $cgids, st1, hlcW1, $hd, $unwindBlock, hterm2))

local macro "close_call_elide_p_wl" T:term "," bundle:term "," key:term "," p:term "," psub:term "," nr:term "," ltrees:term "," hInW:ident "," hd:ident "," stp:ident "," hterm:ident : tactic => `(tactic| (
  try dsimp only [pure, Except.pure, bind, Except.bind] at $hterm ⊢
  refine match_stp_and_imp $hInW.1 ?_
  apply disc_places_bind_stp_wl $T $bundle ($key).env $psub $nr $ltrees $hd (fun q => q.2.1) (fun q => (q.1, withWlHead $hd q.2.1, q.2.2)) $stp (h := $hterm)
  intro resDp hDpW hterm0
  obtain ⟨⟨mP, poTree, st1⟩, hlc, hterm1⟩ := except_bind_ok hterm0
  have hlcW := lowerPlaceCore?_worklist_step $T $bundle ($key).env $p resDp.1 st1 mP poTree $psub $nr true $ltrees $hd hlc
  rw [hlcW.2]
  try dsimp only [pure, Except.pure]
  try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
  try simp only [pure, Except.pure] at hterm1 ⊢
  try rw [except_pure_bind_eq] at hterm1 ⊢
  cases except_pure_ok_eq hterm1
  dsimp only [forInStepWlGoal]
  exact ⟨hlcW.1, rfl⟩))

private theorem close_call_lowerTerm_thm {Q : Type} (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (t : PolyTerminator)
    (psub : List (Nat × GlobalName × Ty)) (eff : Bool) (nr : Std.HashSet Nat)
    (cgids : List Nat) (cyclicGraph? : Option StaticDepGraph)
    (ltrees : List (Nat × PointeeOnlyTree)) (hd : MonoKey × FnName)
    (getSt : Q → MonoState) (withHead : Q → Q) (stp : ForInStep Q)
    (sOuter sIn : MonoState) (m0 : List Statement)
    (mkQ : List Statement → Terminator → MonoState → Q)
    (col : Except String (List PolyPlaceExpr))
    (hInW : WorklistStepInv sOuter sIn)
    (hMk : ∀ stmts mt st'', getSt (mkQ stmts mt st'') = st'' ∧ withHead (mkQ stmts mt st'') = mkQ stmts mt (withWlHead hd st'')) :
    (do
      let discPlaces ← col
      let resDp ← ForIn.forIn discPlaces (sIn, m0) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      let (mt, st'') ← lowerTerm? T bundle env t resDp.1 psub eff nr cgids cyclicGraph? ltrees
      return ForInStep.yield (mkQ resDp.2 mt st'')) = .ok stp →
    forInStepWlGoal getSt withHead sOuter (do
      let discPlaces ← col
      let resDp ← ForIn.forIn discPlaces (withWlHead hd sIn, m0) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      let (mt, st'') ← lowerTerm? T bundle env t resDp.1 psub eff nr cgids cyclicGraph? ltrees
      return ForInStep.yield (mkQ resDp.2 mt st'')) stp := by
  intro hTerm
  refine match_stp_and_imp hInW ?_
  obtain ⟨discPlaces, hcol, hTerm⟩ := except_bind_ok hTerm
  rw [hcol]; dsimp only [pure, Except.pure, bind, Except.bind]
  obtain ⟨resDp, hfor, hTerm⟩ := except_bind_ok hTerm
  have hDpW := disc_places_wl T bundle env psub nr ltrees discPlaces sIn resDp.1 m0 resDp.2 hd hfor
  erw [hDpW.2]; dsimp only [pure, Except.pure, bind, Except.bind]
  obtain ⟨⟨mt, st''⟩, hlt, hTerm⟩ := except_bind_ok hTerm
  have hltW := lowerTerm?_worklist_step T bundle env t resDp.1 st'' mt psub eff nr cgids ltrees (cyclicGraph? := cyclicGraph?) hd hlt
  erw [hltW.2]; dsimp only [pure, Except.pure, bind, Except.bind]
  cases except_pure_ok_eq hTerm
  dsimp only [forInStepWlGoal]
  rcases hMk resDp.2 mt st'' with ⟨hG, hW⟩
  exact ⟨by rw [hG]; exact WorklistStepInv.trans hDpW.1 hltW.1, by rw [hW]⟩

local macro "close_call_lowerTerm_wl" T:term "," bundle:term "," key:term "," psub:term "," eff:term "," nr:term "," cgids:term "," ltrees:term "," hInW:ident "," hd:ident "," stp:ident "," hterm:ident : tactic => `(tactic| (
  try dsimp only [pure, Except.pure, bind, Except.bind] at $hterm ⊢
  refine close_call_lowerTerm_thm $T $bundle ($key).env _ $psub $eff $nr $cgids _ $ltrees $hd
    (fun q => q.2.1) (fun q => (q.1, withWlHead $hd q.2.1, q.2.2)) $stp
    _ _ _ _ _ $hInW.1 (fun _ _ _ => ⟨rfl, rfl⟩) ?_
  exact $hterm))

private theorem list_forIn_worklist_step_goal {α B : Type} (xs : List α)
    (step : α → MonoState × B → Except String (ForInStep (MonoState × B)))
    (hd : MonoKey × FnName)
    (hStep : ∀ a ∈ xs, ∀ s b stp, step a (s, b) = .ok stp →
      forInStepWlGoal Prod.fst (fun p => (withWlHead hd p.1, p.2)) s (step a (withWlHead hd s, b)) stp)
    (s0 sFinal : MonoState) (b0 bFinal : B)
    (hRun : ForIn.forIn xs (s0, b0) step = .ok (sFinal, bFinal)) :
    WorklistStepInv s0 sFinal ∧
    ForIn.forIn xs (withWlHead hd s0, b0) step = .ok (withWlHead hd sFinal, bFinal) :=
  list_forIn_worklist_step xs step hd (fun a ha s b stp h => by
    have hs := hStep a ha s b stp h
    cases stp with
    | done sb => exact hs
    | yield sb => exact hs) s0 sFinal b0 bFinal hRun

private theorem poly_fn_stmt_step_wl (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (psub : List (Nat × GlobalName × Ty)) (nr : Std.HashSet Nat)
    (ltrees : List (Nat × PointeeOnlyTree)) (hd : MonoKey × FnName)
    (peTyFn : PlaceExpr → Option Ty)
    (colStmt : PolyStatement → Except String (List PolyPlaceExpr))
    (st_s : PolyStatement) (qS : MonoState) (mQ : List Statement)
    (sstep : ForInStep (MonoState × List Statement))
    (hsstep : (do
      let discPlaces ← colStmt st_s
      let resDp ← ForIn.forIn discPlaces (qS, mQ) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      let (ms, st') : Statement × MonoState ← match st_s with
        | .Assign dest (.GetDiscriminant place (some ptId)) => do
          let mPt ← resolvePolyTy? T bundle env ptId
          match mPt with
          | .Enum _ enumDiscTy _ _ _ =>
            let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
            match peTyFn mDest with
            | some (.Int destIt) =>
              if destIt != enumDiscTy then
                let (mPlace, st2) ← lowerPlace? T bundle env place st1 psub nr ltrees
                pure (Statement.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)), st2)
              else
                lowerStmt? T bundle env st_s resDp.1 psub nr ltrees
            | _ =>
              lowerStmt? T bundle env st_s resDp.1 psub nr ltrees
          | _ =>
            let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
            if peTyFn mDest == some unitTy then
              pure (Statement.Assign mDest (.Tuple [] unitTy), st1)
            else
              let destIntTy := match peTyFn mDest with
                | some (.Int it) => it
                | _ => u8IntTy
              pure (Statement.Assign mDest (.Constant (.Int 0) (.Int destIntTy)), st1)
        | _ => lowerStmt? T bundle env st_s resDp.1 psub nr ltrees
      return ForInStep.yield (st', resDp.2 ++ [ms])) = .ok sstep) :
    forInStepWlGoal Prod.fst (fun p => (withWlHead hd p.1, p.2)) qS (do
      let discPlaces ← colStmt st_s
      let resDp ← ForIn.forIn discPlaces (withWlHead hd qS, mQ) (fun dp __s => do
        let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
        return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
      let (ms, st') : Statement × MonoState ← match st_s with
        | .Assign dest (.GetDiscriminant place (some ptId)) => do
          let mPt ← resolvePolyTy? T bundle env ptId
          match mPt with
          | .Enum _ enumDiscTy _ _ _ =>
            let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
            match peTyFn mDest with
            | some (.Int destIt) =>
              if destIt != enumDiscTy then
                let (mPlace, st2) ← lowerPlace? T bundle env place st1 psub nr ltrees
                pure (Statement.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)), st2)
              else
                lowerStmt? T bundle env st_s resDp.1 psub nr ltrees
            | _ =>
              lowerStmt? T bundle env st_s resDp.1 psub nr ltrees
          | _ =>
            let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
            if peTyFn mDest == some unitTy then
              pure (Statement.Assign mDest (.Tuple [] unitTy), st1)
            else
              let destIntTy := match peTyFn mDest with
                | some (.Int it) => it
                | _ => u8IntTy
              pure (Statement.Assign mDest (.Constant (.Int 0) (.Int destIntTy)), st1)
        | _ => lowerStmt? T bundle env st_s resDp.1 psub nr ltrees
      return ForInStep.yield (st', resDp.2 ++ [ms])) sstep := by
  apply disc_places_bind_stp_wl T bundle env psub nr ltrees hd Prod.fst (fun p => (withWlHead hd p.1, p.2)) sstep (h := hsstep)
  intro resDp _ hsstep
  cases st_s with
  | Assign dest src =>
    cases src with
    | GetDiscriminant pl pt? =>
      cases pt? with
      | none =>
        obtain ⟨⟨ms, st'⟩, hls, hsstep⟩ := except_bind_ok hsstep
        cases except_pure_ok_eq hsstep
        have hlsW := lowerStmt?_worklist_step T bundle env _ resDp.1 st' ms psub nr ltrees hd hls
        rw [hlsW.2]
        try dsimp only [pure, Except.pure, bind, Except.bind]
        try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
        dsimp only [forInStepWlGoal]
        exact ⟨hlsW.1, rfl⟩
      | some ptId =>
        dsimp only at hsstep ⊢
        obtain ⟨mPt, hmPt, hsstep⟩ := except_bind_ok hsstep
        rw [hmPt]
        try dsimp only [bind, Except.bind]
        try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
        cases mPt with
        | Enum _ enumDiscTy _ _ _ =>
          dsimp only at hsstep ⊢
          obtain ⟨⟨mDest, st1⟩, hlp1, hsstep⟩ := except_bind_ok hsstep
          have hlp1W := lowerPlace?_worklist_step T bundle env dest resDp.1 st1 mDest psub nr ltrees hd hlp1
          rw [hlp1W.2]
          try dsimp only [bind, Except.bind]
          try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
          cases hpe : peTyFn mDest with
          | none =>
            simp only [hpe] at hsstep ⊢
            obtain ⟨⟨ms, st'⟩, hls, hsstep⟩ := except_bind_ok hsstep
            cases except_pure_ok_eq hsstep
            have hlsW := lowerStmt?_worklist_step T bundle env _ resDp.1 st' ms psub nr ltrees hd hls
            rw [hlsW.2]
            try dsimp only [pure, Except.pure, bind, Except.bind]
            try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
            dsimp only [forInStepWlGoal]
            exact ⟨hlsW.1, rfl⟩
          | some dTy =>
            cases dTy with
            | Int destIt =>
              simp only [hpe] at hsstep ⊢
              rcases if_bool_cases hsstep with ⟨hne, hsstep⟩ | ⟨hne, hsstep⟩
              · simp only [hne, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hsstep ⊢
                obtain ⟨⟨mPlace, st2⟩, hlp2, hsstep⟩ := except_bind_ok hsstep
                have hlp2W := lowerPlace?_worklist_step T bundle env pl st1 st2 mPlace psub nr ltrees hd hlp2
                rw [hlp2W.2]
                dsimp only [pure, Except.pure, bind, Except.bind] at hsstep ⊢
                cases except_pure_ok_eq hsstep
                dsimp only [forInStepWlGoal]
                exact ⟨WorklistStepInv.trans hlp1W.1 hlp2W.1, rfl⟩
              · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hsstep ⊢
                obtain ⟨⟨ms, st'⟩, hls, hsstep⟩ := except_bind_ok hsstep
                cases except_pure_ok_eq hsstep
                have hlsW := lowerStmt?_worklist_step T bundle env _ resDp.1 st' ms psub nr ltrees hd hls
                rw [hlsW.2]
                try dsimp only [pure, Except.pure, bind, Except.bind]
                try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
                dsimp only [forInStepWlGoal]
                exact ⟨hlsW.1, rfl⟩
            | _ =>
              all_goals (
                simp only [hpe] at hsstep ⊢
                obtain ⟨⟨ms, st'⟩, hls, hsstep⟩ := except_bind_ok hsstep
                cases except_pure_ok_eq hsstep
                have hlsW := lowerStmt?_worklist_step T bundle env _ resDp.1 st' ms psub nr ltrees hd hls
                rw [hlsW.2]
                try dsimp only [pure, Except.pure, bind, Except.bind]
                try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
                dsimp only [forInStepWlGoal]
                exact ⟨hlsW.1, rfl⟩)
        | _ =>
          all_goals (
            dsimp only at hsstep ⊢
            obtain ⟨⟨mDest, st1⟩, hlp, hsstep⟩ := except_bind_ok hsstep
            have hlpW := lowerPlace?_worklist_step T bundle env dest resDp.1 st1 mDest psub nr ltrees hd hlp
            rw [hlpW.2]
            try dsimp only [bind, Except.bind]
            try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
            rcases if_bool_cases hsstep with ⟨hunit, hsstep⟩ | ⟨hunit, hsstep⟩
            · simp only [hunit, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hsstep ⊢
              cases except_pure_ok_eq hsstep
              dsimp only [forInStepWlGoal]
              exact ⟨hlpW.1, rfl⟩
            · simp only [hunit, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hsstep ⊢
              cases except_pure_ok_eq hsstep
              dsimp only [forInStepWlGoal]
              exact ⟨hlpW.1, rfl⟩)
    | _ =>
      all_goals (
        obtain ⟨⟨ms, st'⟩, hls, hsstep⟩ := except_bind_ok hsstep
        cases except_pure_ok_eq hsstep
        have hlsW := lowerStmt?_worklist_step T bundle env _ resDp.1 st' ms psub nr ltrees hd hls
        rw [hlsW.2]
        try dsimp only [pure, Except.pure, bind, Except.bind]
        try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
        dsimp only [forInStepWlGoal]
        exact ⟨hlsW.1, rfl⟩)
  | _ =>
    all_goals (
      obtain ⟨⟨ms, st'⟩, hls, hsstep⟩ := except_bind_ok hsstep
      cases except_pure_ok_eq hsstep
      have hlsW := lowerStmt?_worklist_step T bundle env _ resDp.1 st' ms psub nr ltrees hd hls
      rw [hlsW.2]
      try dsimp only [pure, Except.pure, bind, Except.bind]
      try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
      dsimp only [forInStepWlGoal]
      exact ⟨hlsW.1, rfl⟩)

local macro "close_noop_ret_tail_wl" T:term "," bundle:term "," env:term "," ret:term "," psub:term "," nr:term "," ltrees:term "," q:ident "," peTyFn:ident "," hCurW:term "," hd:ident "," stp:ident "," hterm:ident : tactic => `(tactic| (
  dsimp only [pure, Except.pure, bind, Except.bind] at $hterm ⊢
  refine match_stp_and_imp $hCurW ?_
  apply disc_places_bind_stp_wl $T $bundle $env $psub $nr $ltrees $hd (fun q => q.2.1) (fun q => (q.1, withWlHead $hd q.2.1, q.2.2)) $stp (h := $hterm)
  intro resRetDp _ htermR0
  obtain ⟨⟨mRet, stR⟩, hlr, htermR1⟩ := except_bind_ok htermR0
  have hlrW := lowerPlace?_worklist_step $T $bundle $env $ret resRetDp.1 stR mRet $psub $nr $ltrees $hd hlr
  rw [hlrW.2]
  dsimp only [pure, Except.pure, bind, Except.bind] at htermR1 ⊢
  cases hpe : ($peTyFn ($q).1 mRet == some unitTy)
  · simp only [hpe, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at htermR1 ⊢
    cases except_pure_ok_eq htermR1
    dsimp only [forInStepWlGoal]
    exact ⟨hlrW.1, rfl⟩
  · simp only [hpe, ↓reduceIte, pure, Except.pure, bind, Except.bind] at htermR1 ⊢
    cases except_pure_ok_eq htermR1
    dsimp only [forInStepWlGoal]
    exact ⟨hlrW.1, rfl⟩))

private theorem poly_fn_drop_step_wl (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (blocks : List (Nat × PolyBasicBlock))
    (psub : List (Nat × GlobalName × Ty)) (eff : Bool) (nr : Std.HashSet Nat)
    (cgids : List Nat) (cyclicGraph? : Option StaticDepGraph)
    (ltrees : List (Nat × PointeeOnlyTree)) (hd : MonoKey × FnName)
    (stp : ForInStep (SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock))
    (bid : Nat) (blkKind : BbKind)
    (q : SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock)
    (sIn : MonoState) (m0 : List Statement)
    (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
    (nextBlock : Nat) (unwindBlock packAlign? : Option Nat)
    (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
    (colPlace : PolyPlaceExpr → Except String (List PolyPlaceExpr))
    (mentionsNr : PolyPlaceExpr → Bool)
    (hInW : WorklistStepInv q.2.1 sIn) :
    ((do
      let mut localsMap := q.1
      let mut cur := sIn
      let mut nextLid := q.2.2.1
      let mut nextBid := q.2.2.2.1
      let mut blocksMap := q.2.2.2.2
      let mut mStmts : List Statement := m0
      let mTerm : Terminator ← do
        let resolvedCallee ← resolveCalleeFull? T bundle env callee
        let needsDrop ← dropCalleeNeedsDrop? T bundle env callee resolvedCallee
        let placeDeadStmts : List Statement :=
          (placeDeads.filter fun l => !psub.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
        if !needsDrop then
          let discPlaces ← colPlace place
          for dp in discPlaces do
            let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
            mStmts := mStmts ++ [Statement.PlaceMention mDp]
            cur := stD
          let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
          cur := st1
          mStmts := mStmts ++ (Statement.PlaceMention mPlace :: placeDeadStmts)
          pure (.Goto ⟨mkName nextBlock⟩)
        else
          let needStage : Bool ← match packAlign? with
            | some packN =>
              let r ← resolvePoly? T bundle env ty true
              match r.pointee.layout with
              | .Sized _ al => pure (al.bytes.toNat > packN)
              | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
            | none => pure false
          let retLocId := nextLid
          nextLid := nextLid + 1
          let retLoc : LocalName := ⟨mkName retLocId⟩
          localsMap := (localsMap.insert retLoc unitTy).2
          let afterBbId := nextBid
          nextBid := nextBid + 1
          let afterBb : BbName := ⟨mkName afterBbId⟩
          let dropMentionsCyclic : Bool :=
            !nr.isEmpty &&
            (mentionsNr place ||
              match packedSub? with
              | some (base, _, _) => mentionsNr base
              | none => false)
          let calleeCyclicArgs : List Nat := if dropMentionsCyclic then [0] else []
          if needStage then
            let mTy ← resolvePolyTy? T bundle env ty
            let some (.Sized _ _) := mTy.layout? T
              | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
            let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
            let tmpLocId := nextLid
            nextLid := nextLid + 1
            let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
            localsMap := (localsMap.insert tmpLoc mTy).2
            let stageLoadExpr : ValueExpr ← match packedSub? with
              | some (base, fromIdx, count) =>
                let discPlaces ← colPlace base
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                  mStmts := mStmts ++ [Statement.PlaceMention mDp]
                  cur := stD
                let (mBase, st1) ← lowerPlace? T bundle env base cur psub nr ltrees
                cur := st1
                let usizeTy : Ty := .Int (IntType.usizeTy T)
                let elemLoads := (List.range count).map fun i =>
                  ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy))
                pure (ValueExpr.Tuple elemLoads mTy)
              | none =>
                let discPlaces ← colPlace place
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                  mStmts := mStmts ++ [Statement.PlaceMention mDp]
                  cur := stD
                let (mPlace, st1) ← lowerPlace? T bundle env place cur psub nr ltrees
                cur := st1
                pure (ValueExpr.Load mPlace)
            let doValidate := tyNeedsValidate mTy && !dropMentionsCyclic
            mStmts := mStmts ++
              [Statement.StorageLive tmpLoc, Statement.Assign (.Local tmpLoc) stageLoadExpr] ++
              (if doValidate then [Statement.Validate (.Local tmpLoc) false] else []) ++
              [Statement.StorageLive retLoc]
            let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
            blocksMap := (blocksMap.insert afterBb {
              statements := deadStmts
              terminator := .Goto ⟨mkName nextBlock⟩
              kind := blkKind
            }).2
            let uwBb? ← match unwindBlock with
              | none => pure none
              | some u =>
                let uwBbId := nextBid
                nextBid := nextBid + 1
                let uwBb : BbName := ⟨mkName uwBbId⟩
                let uwKind : BbKind :=
                  match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                  | some (_, ublk) => ublk.kind
                  | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                blocksMap := (blocksMap.insert uwBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName u⟩
                  kind := uwKind
                }).2
                pure (some uwBb)
            let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
              [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
              (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
            cur := st2
            pure dropTerm
          else
            let discPlaces ← colPlace place
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
              mStmts := mStmts ++ [Statement.PlaceMention mDp]
              cur := stD
            let mk ← resolveMetaKind? T bundle env ty
            let rawPtrTy : PtrType := .Raw mk
            let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
            cur := st1
            mStmts := mStmts ++ [Statement.StorageLive retLoc]
            let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
            blocksMap := (blocksMap.insert afterBb {
              statements := deadStmts
              terminator := .Goto ⟨mkName nextBlock⟩
              kind := blkKind
            }).2
            let uwBb? ← match unwindBlock with
              | none => pure none
              | some u =>
                let uwBbId := nextBid
                nextBid := nextBid + 1
                let uwBb : BbName := ⟨mkName uwBbId⟩
                let uwKind : BbKind :=
                  match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                  | some (_, ublk) => ublk.kind
                  | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                blocksMap := (blocksMap.insert uwBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName u⟩
                  kind := uwKind
                }).2
                pure (some uwBb)
            let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
              [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
              (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
            cur := st2
            pure dropTerm
      return ForInStep.yield (localsMap, cur, nextLid, nextBid, (blocksMap.insert ⟨mkName bid⟩ { statements := mStmts, terminator := mTerm, kind := blkKind }).2)) :
      Except String (ForInStep (SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock))) = .ok stp →
    forInStepWlGoal (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) q.2.1
      (do
        let mut localsMap := q.1
        let mut cur := withWlHead hd sIn
        let mut nextLid := q.2.2.1
        let mut nextBid := q.2.2.2.1
        let mut blocksMap := q.2.2.2.2
        let mut mStmts : List Statement := m0
        let mTerm : Terminator ← do
          let resolvedCallee ← resolveCalleeFull? T bundle env callee
          let needsDrop ← dropCalleeNeedsDrop? T bundle env callee resolvedCallee
          let placeDeadStmts : List Statement :=
            (placeDeads.filter fun l => !psub.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
          if !needsDrop then
            let discPlaces ← colPlace place
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
              mStmts := mStmts ++ [Statement.PlaceMention mDp]
              cur := stD
            let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
            cur := st1
            mStmts := mStmts ++ (Statement.PlaceMention mPlace :: placeDeadStmts)
            pure (.Goto ⟨mkName nextBlock⟩)
          else
            let needStage : Bool ← match packAlign? with
              | some packN =>
                let r ← resolvePoly? T bundle env ty true
                match r.pointee.layout with
                | .Sized _ al => pure (al.bytes.toNat > packN)
                | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
              | none => pure false
            let retLocId := nextLid
            nextLid := nextLid + 1
            let retLoc : LocalName := ⟨mkName retLocId⟩
            localsMap := (localsMap.insert retLoc unitTy).2
            let afterBbId := nextBid
            nextBid := nextBid + 1
            let afterBb : BbName := ⟨mkName afterBbId⟩
            let dropMentionsCyclic : Bool :=
              !nr.isEmpty &&
              (mentionsNr place ||
                match packedSub? with
                | some (base, _, _) => mentionsNr base
                | none => false)
            let calleeCyclicArgs : List Nat := if dropMentionsCyclic then [0] else []
            if needStage then
              let mTy ← resolvePolyTy? T bundle env ty
              let some (.Sized _ _) := mTy.layout? T
                | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
              let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
              let tmpLocId := nextLid
              nextLid := nextLid + 1
              let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
              localsMap := (localsMap.insert tmpLoc mTy).2
              let stageLoadExpr : ValueExpr ← match packedSub? with
                | some (base, fromIdx, count) =>
                  let discPlaces ← colPlace base
                  for dp in discPlaces do
                    let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                    mStmts := mStmts ++ [Statement.PlaceMention mDp]
                    cur := stD
                  let (mBase, st1) ← lowerPlace? T bundle env base cur psub nr ltrees
                  cur := st1
                  let usizeTy : Ty := .Int (IntType.usizeTy T)
                  let elemLoads := (List.range count).map fun i =>
                    ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy))
                  pure (ValueExpr.Tuple elemLoads mTy)
                | none =>
                  let discPlaces ← colPlace place
                  for dp in discPlaces do
                    let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                    mStmts := mStmts ++ [Statement.PlaceMention mDp]
                    cur := stD
                  let (mPlace, st1) ← lowerPlace? T bundle env place cur psub nr ltrees
                  cur := st1
                  pure (ValueExpr.Load mPlace)
              let doValidate := tyNeedsValidate mTy && !dropMentionsCyclic
              mStmts := mStmts ++
                [Statement.StorageLive tmpLoc, Statement.Assign (.Local tmpLoc) stageLoadExpr] ++
                (if doValidate then [Statement.Validate (.Local tmpLoc) false] else []) ++
                [Statement.StorageLive retLoc]
              let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
              blocksMap := (blocksMap.insert afterBb {
                statements := deadStmts
                terminator := .Goto ⟨mkName nextBlock⟩
                kind := blkKind
              }).2
              let uwBb? ← match unwindBlock with
                | none => pure none
                | some u =>
                  let uwBbId := nextBid
                  nextBid := nextBid + 1
                  let uwBb : BbName := ⟨mkName uwBbId⟩
                  let uwKind : BbKind :=
                    match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                    | some (_, ublk) => ublk.kind
                    | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                  blocksMap := (blocksMap.insert uwBb {
                    statements := deadStmts
                    terminator := .Goto ⟨mkName u⟩
                    kind := uwKind
                  }).2
                  pure (some uwBb)
              let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
                (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
              cur := st2
              pure dropTerm
            else
              let discPlaces ← colPlace place
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                mStmts := mStmts ++ [Statement.PlaceMention mDp]
                cur := stD
              let mk ← resolveMetaKind? T bundle env ty
              let rawPtrTy : PtrType := .Raw mk
              let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
              cur := st1
              mStmts := mStmts ++ [Statement.StorageLive retLoc]
              let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
              blocksMap := (blocksMap.insert afterBb {
                statements := deadStmts
                terminator := .Goto ⟨mkName nextBlock⟩
                kind := blkKind
              }).2
              let uwBb? ← match unwindBlock with
                | none => pure none
                | some u =>
                  let uwBbId := nextBid
                  nextBid := nextBid + 1
                  let uwBb : BbName := ⟨mkName uwBbId⟩
                  let uwKind : BbKind :=
                    match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                    | some (_, ublk) => ublk.kind
                    | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                  blocksMap := (blocksMap.insert uwBb {
                    statements := deadStmts
                    terminator := .Goto ⟨mkName u⟩
                    kind := uwKind
                  }).2
                  pure (some uwBb)
              let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
                (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
              cur := st2
              pure dropTerm
        return ForInStep.yield (localsMap, cur, nextLid, nextBid, (blocksMap.insert ⟨mkName bid⟩ { statements := mStmts, terminator := mTerm, kind := blkKind }).2)) stp := by
  intro hterm
  dsimp only at hterm ⊢
  obtain ⟨rc, hrc, hterm⟩ := except_bind_ok hterm
  rw [hrc]
  dsimp only [bind, Except.bind] at hterm ⊢
  try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
  obtain ⟨needsDrop, hnd, hterm⟩ := except_bind_ok hterm
  rw [hnd]
  dsimp only [bind, Except.bind] at hterm ⊢
  try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
  cases hndB : !needsDrop <;> simp only [hndB, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
  · cases packAlign? with
    | none =>
      simp only [pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
      refine match_stp_and_imp hInW ?_
      apply disc_places_bind_stp_wl T bundle env psub nr ltrees hd (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) stp (h := hterm)
      intro resDp _ hterm0
      obtain ⟨mk, hmk, hterm1⟩ := except_bind_ok hterm0
      rw [hmk]
      try dsimp only [bind, Except.bind] at hterm1 ⊢
      try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
      obtain ⟨⟨mPlace, poTree, st1⟩, hlc, hterm2⟩ := except_bind_ok hterm1
      have hlcW := lowerPlaceCore?_worklist_step T bundle env place resDp.1 st1 mPlace poTree psub nr true ltrees hd hlc
      rw [hlcW.2]
      try dsimp only
      try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
      have hlcW1 := hlcW.1
      close_drop_uw_call_wl T, bundle, rc, eff, cgids, st1, hlcW1, hd, unwindBlock, hterm2
    | some packN =>
      dsimp only at hterm ⊢
      obtain ⟨r, hr, hterm⟩ := except_bind_ok hterm
      rw [hr]
      dsimp only [bind, Except.bind] at hterm ⊢
      try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
      cases hrl : r.pointee.layout with
      | Tuple _ _ | Slice _ _ | TraitObject _ =>
        try rw [hrl] at hterm
        dsimp only at hterm; cases hterm
      | Sized _ al =>
        try rw [hrl] at hterm
        try rw [hrl]
        simp only [pure, Except.pure] at hterm ⊢
        cases hnsB : decide (al.bytes.toNat > packN) <;>
          simp only [hnsB, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
        · refine match_stp_and_imp hInW ?_
          apply disc_places_bind_stp_wl T bundle env psub nr ltrees hd (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) stp (h := hterm)
          intro resDp _ hterm0
          obtain ⟨mk, hmk, hterm1⟩ := except_bind_ok hterm0
          rw [hmk]
          try dsimp only [bind, Except.bind] at hterm1 ⊢
          try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
          obtain ⟨⟨mPlace, poTree, st1⟩, hlc, hterm2⟩ := except_bind_ok hterm1
          have hlcW := lowerPlaceCore?_worklist_step T bundle env place resDp.1 st1 mPlace poTree psub nr true ltrees hd hlc
          rw [hlcW.2]
          try dsimp only
          try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
          have hlcW1 := hlcW.1
          close_drop_uw_call_wl T, bundle, rc, eff, cgids, st1, hlcW1, hd, unwindBlock, hterm2
        · obtain ⟨mTy, hmTy, hterm⟩ := except_bind_ok hterm
          rw [hmTy]
          dsimp only [bind, Except.bind] at hterm ⊢
          try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
          cases hlay : mTy.layout? T with
          | none =>
            try rw [hlay] at hterm
            dsimp only at hterm; cases hterm
          | some lay =>
            cases lay with
            | Slice _ _ | TraitObject _ | Tuple _ _ =>
              try rw [hlay] at hterm
              dsimp only at hterm; cases hterm
            | Sized _ _ =>
              try rw [hlay] at hterm
              try rw [hlay]
              dsimp only at hterm ⊢
              cases packedSub? with
              | none =>
                dsimp only at hterm ⊢
                refine match_stp_and_imp hInW ?_
                apply disc_places_bind_stp_wl T bundle env psub nr ltrees hd (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) stp (h := hterm)
                intro resDp _ hterm
                obtain ⟨⟨mPlace, st1⟩, hlp, hterm⟩ := except_bind_ok hterm
                have hlpW := lowerPlace?_worklist_step T bundle env place resDp.1 st1 mPlace psub nr ltrees hd hlp
                rw [hlpW.2]
                dsimp only
                try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
                have hlpW1 := hlpW.1
                close_drop_uw_call_wl T, bundle, rc, eff, cgids, st1, hlpW1, hd, unwindBlock, hterm
              | some ps3 =>
                dsimp only at hterm ⊢
                refine match_stp_and_imp hInW ?_
                apply disc_places_bind_stp_wl T bundle env psub nr ltrees hd (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) stp (h := hterm)
                intro resDp _ hterm
                obtain ⟨⟨mBase, st1⟩, hlp, hterm⟩ := except_bind_ok hterm
                have hlpW := lowerPlace?_worklist_step T bundle env ps3.1 resDp.1 st1 mBase psub nr ltrees hd hlp
                rw [hlpW.2]
                dsimp only
                try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
                have hlpW1 := hlpW.1
                close_drop_uw_call_wl T, bundle, rc, eff, cgids, st1, hlpW1, hd, unwindBlock, hterm
  · refine match_stp_and_imp hInW ?_
    apply disc_places_bind_stp_wl T bundle env psub nr ltrees hd (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) stp (h := hterm)
    intro resDp _ hterm
    obtain ⟨⟨mPlace, poTree, st1⟩, hlc, hterm⟩ := except_bind_ok hterm
    have hlcW := lowerPlaceCore?_worklist_step T bundle env place resDp.1 st1 mPlace poTree psub nr true ltrees hd hlc
    rw [hlcW.2]
    dsimp only [pure, Except.pure]
    try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
    cases except_pure_ok_eq hterm
    dsimp only [forInStepWlGoal]
    exact ⟨hlcW.1, rfl⟩

private theorem poly_fn_blk_term_wl (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (blocks : List (Nat × PolyBasicBlock))
    (psub : List (Nat × GlobalName × Ty)) (eff : Bool) (nr : Std.HashSet Nat)
    (cgids : List Nat) (cyclicGraph? : Option StaticDepGraph)
    (ltrees : List (Nat × PointeeOnlyTree)) (hd : MonoKey × FnName)
    (stp : ForInStep (SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock))
    (bid : Nat) (blkKind : BbKind) (term : PolyTerminator)
    (q : SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock)
    (sIn : MonoState) (m0 : List Statement)
    (colPlace : PolyPlaceExpr → Except String (List PolyPlaceExpr))
    (colTerm : PolyTerminator → Except String (List PolyPlaceExpr))
    (peTyFn : SpecMap LocalName Ty → PlaceExpr → Option Ty)
    (mentionsNr : PolyPlaceExpr → Bool)
    (hInW : WorklistStepInv q.2.1 sIn) :
    ((do
      let mut localsMap := q.1
      let mut cur := sIn
      let mut nextLid := q.2.2.1
      let mut nextBid := q.2.2.2.1
      let mut blocksMap := q.2.2.2.2
      let mut mStmts : List Statement := m0
      let mTerm : Terminator ← match term with
        | .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads => do
          let resolvedCallee ← resolveCalleeFull? T bundle env callee
          let needsDrop ← dropCalleeNeedsDrop? T bundle env callee resolvedCallee
          let placeDeadStmts : List Statement :=
            (placeDeads.filter fun l => !psub.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
          if !needsDrop then
            let discPlaces ← colPlace place
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
              mStmts := mStmts ++ [Statement.PlaceMention mDp]
              cur := stD
            let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
            cur := st1
            mStmts := mStmts ++ (Statement.PlaceMention mPlace :: placeDeadStmts)
            pure (.Goto ⟨mkName nextBlock⟩)
          else
            let needStage : Bool ← match packAlign? with
              | some packN =>
                let r ← resolvePoly? T bundle env ty true
                match r.pointee.layout with
                | .Sized _ al => pure (al.bytes.toNat > packN)
                | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
              | none => pure false
            let retLocId := nextLid
            nextLid := nextLid + 1
            let retLoc : LocalName := ⟨mkName retLocId⟩
            localsMap := (localsMap.insert retLoc unitTy).2
            let afterBbId := nextBid
            nextBid := nextBid + 1
            let afterBb : BbName := ⟨mkName afterBbId⟩
            let dropMentionsCyclic : Bool :=
              !nr.isEmpty &&
              (mentionsNr place ||
                match packedSub? with
                | some (base, _, _) => mentionsNr base
                | none => false)
            let calleeCyclicArgs : List Nat := if dropMentionsCyclic then [0] else []
            if needStage then
              let mTy ← resolvePolyTy? T bundle env ty
              let some (.Sized _ _) := mTy.layout? T
                | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
              let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
              let tmpLocId := nextLid
              nextLid := nextLid + 1
              let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
              localsMap := (localsMap.insert tmpLoc mTy).2
              let stageLoadExpr : ValueExpr ← match packedSub? with
                | some (base, fromIdx, count) =>
                  let discPlaces ← colPlace base
                  for dp in discPlaces do
                    let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                    mStmts := mStmts ++ [Statement.PlaceMention mDp]
                    cur := stD
                  let (mBase, st1) ← lowerPlace? T bundle env base cur psub nr ltrees
                  cur := st1
                  let usizeTy : Ty := .Int (IntType.usizeTy T)
                  let elemLoads := (List.range count).map fun i =>
                    ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy))
                  pure (ValueExpr.Tuple elemLoads mTy)
                | none =>
                  let discPlaces ← colPlace place
                  for dp in discPlaces do
                    let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                    mStmts := mStmts ++ [Statement.PlaceMention mDp]
                    cur := stD
                  let (mPlace, st1) ← lowerPlace? T bundle env place cur psub nr ltrees
                  cur := st1
                  pure (ValueExpr.Load mPlace)
              let doValidate := tyNeedsValidate mTy && !dropMentionsCyclic
              mStmts := mStmts ++
                [Statement.StorageLive tmpLoc, Statement.Assign (.Local tmpLoc) stageLoadExpr] ++
                (if doValidate then [Statement.Validate (.Local tmpLoc) false] else []) ++
                [Statement.StorageLive retLoc]
              let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
              blocksMap := (blocksMap.insert afterBb {
                statements := deadStmts
                terminator := .Goto ⟨mkName nextBlock⟩
                kind := blkKind
              }).2
              let uwBb? ← match unwindBlock with
                | none => pure none
                | some u =>
                  let uwBbId := nextBid
                  nextBid := nextBid + 1
                  let uwBb : BbName := ⟨mkName uwBbId⟩
                  let uwKind : BbKind :=
                    match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                    | some (_, ublk) => ublk.kind
                    | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                  blocksMap := (blocksMap.insert uwBb {
                    statements := deadStmts
                    terminator := .Goto ⟨mkName u⟩
                    kind := uwKind
                  }).2
                  pure (some uwBb)
              let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
                (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
              cur := st2
              pure dropTerm
            else
              let discPlaces ← colPlace place
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                mStmts := mStmts ++ [Statement.PlaceMention mDp]
                cur := stD
              let mk ← resolveMetaKind? T bundle env ty
              let rawPtrTy : PtrType := .Raw mk
              let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
              cur := st1
              mStmts := mStmts ++ [Statement.StorageLive retLoc]
              let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
              blocksMap := (blocksMap.insert afterBb {
                statements := deadStmts
                terminator := .Goto ⟨mkName nextBlock⟩
                kind := blkKind
              }).2
              let uwBb? ← match unwindBlock with
                | none => pure none
                | some u =>
                  let uwBbId := nextBid
                  nextBid := nextBid + 1
                  let uwBb : BbName := ⟨mkName uwBbId⟩
                  let uwKind : BbKind :=
                    match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                    | some (_, ublk) => ublk.kind
                    | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                  blocksMap := (blocksMap.insert uwBb {
                    statements := deadStmts
                    terminator := .Goto ⟨mkName u⟩
                    kind := uwKind
                  }).2
                  pure (some uwBb)
              let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
                (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
              cur := st2
              pure dropTerm
        | .Call callee _ args ret nextOpt _ => do
          let rc ← resolveCalleeFull? T bundle env callee
          match rc with
          | .noopDestruct =>
            match args with
            | [.ByValue (.AddrOf p _)] =>
              let discPlaces ← colPlace p
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                mStmts := mStmts ++ [Statement.PlaceMention mDp]
                cur := stD
              let (mP, _, st1) ← lowerPlaceCore? T bundle env p cur psub nr true ltrees
              cur := st1
              mStmts := mStmts ++ [Statement.PlaceMention mP]
            | _ => pure ()
            let retDiscPlaces ← colPlace ret
            for dp in retDiscPlaces do
              let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
              mStmts := mStmts ++ [Statement.PlaceMention mDp]
              cur := stD
            let (mRet, stR) ← lowerPlace? T bundle env ret cur psub nr ltrees
            cur := stR
            if peTyFn localsMap mRet == some unitTy then
              mStmts := mStmts ++ [Statement.Assign mRet (ValueExpr.Tuple [] unitTy)]
            pure (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
          | _ =>
            let discPlaces ← colTerm term
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
              mStmts := mStmts ++ [Statement.PlaceMention mDp]
              cur := stD
            let (mt, st'') ← lowerTerm? T bundle env term cur psub eff nr cgids cyclicGraph? ltrees
            cur := st''
            pure mt
        | _ => do
          let discPlaces ← colTerm term
          for dp in discPlaces do
            let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
            mStmts := mStmts ++ [Statement.PlaceMention mDp]
            cur := stD
          let (mt, st'') ← lowerTerm? T bundle env term cur psub eff nr cgids cyclicGraph? ltrees
          cur := st''
          pure mt
      return ForInStep.yield (localsMap, cur, nextLid, nextBid, (blocksMap.insert ⟨mkName bid⟩ { statements := mStmts, terminator := mTerm, kind := blkKind }).2)) :
      Except String (ForInStep (SpecMap LocalName Ty × MonoState × Nat × Nat × SpecMap BbName BasicBlock))) = .ok stp →
    forInStepWlGoal (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) q.2.1
      (do
        let mut localsMap := q.1
        let mut cur := withWlHead hd sIn
        let mut nextLid := q.2.2.1
        let mut nextBid := q.2.2.2.1
        let mut blocksMap := q.2.2.2.2
        let mut mStmts : List Statement := m0
        let mTerm : Terminator ← match term with
          | .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads => do
            let resolvedCallee ← resolveCalleeFull? T bundle env callee
            let needsDrop ← dropCalleeNeedsDrop? T bundle env callee resolvedCallee
            let placeDeadStmts : List Statement :=
              (placeDeads.filter fun l => !psub.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
            if !needsDrop then
              let discPlaces ← colPlace place
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                mStmts := mStmts ++ [Statement.PlaceMention mDp]
                cur := stD
              let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
              cur := st1
              mStmts := mStmts ++ (Statement.PlaceMention mPlace :: placeDeadStmts)
              pure (.Goto ⟨mkName nextBlock⟩)
            else
              let needStage : Bool ← match packAlign? with
                | some packN =>
                  let r ← resolvePoly? T bundle env ty true
                  match r.pointee.layout with
                  | .Sized _ al => pure (al.bytes.toNat > packN)
                  | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
                | none => pure false
              let retLocId := nextLid
              nextLid := nextLid + 1
              let retLoc : LocalName := ⟨mkName retLocId⟩
              localsMap := (localsMap.insert retLoc unitTy).2
              let afterBbId := nextBid
              nextBid := nextBid + 1
              let afterBb : BbName := ⟨mkName afterBbId⟩
              let dropMentionsCyclic : Bool :=
                !nr.isEmpty &&
                (mentionsNr place ||
                  match packedSub? with
                  | some (base, _, _) => mentionsNr base
                  | none => false)
              let calleeCyclicArgs : List Nat := if dropMentionsCyclic then [0] else []
              if needStage then
                let mTy ← resolvePolyTy? T bundle env ty
                let some (.Sized _ _) := mTy.layout? T
                  | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
                let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
                let tmpLocId := nextLid
                nextLid := nextLid + 1
                let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
                localsMap := (localsMap.insert tmpLoc mTy).2
                let stageLoadExpr : ValueExpr ← match packedSub? with
                  | some (base, fromIdx, count) =>
                    let discPlaces ← colPlace base
                    for dp in discPlaces do
                      let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                      mStmts := mStmts ++ [Statement.PlaceMention mDp]
                      cur := stD
                    let (mBase, st1) ← lowerPlace? T bundle env base cur psub nr ltrees
                    cur := st1
                    let usizeTy : Ty := .Int (IntType.usizeTy T)
                    let elemLoads := (List.range count).map fun i =>
                      ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy))
                    pure (ValueExpr.Tuple elemLoads mTy)
                  | none =>
                    let discPlaces ← colPlace place
                    for dp in discPlaces do
                      let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                      mStmts := mStmts ++ [Statement.PlaceMention mDp]
                      cur := stD
                    let (mPlace, st1) ← lowerPlace? T bundle env place cur psub nr ltrees
                    cur := st1
                    pure (ValueExpr.Load mPlace)
                let doValidate := tyNeedsValidate mTy && !dropMentionsCyclic
                mStmts := mStmts ++
                  [Statement.StorageLive tmpLoc, Statement.Assign (.Local tmpLoc) stageLoadExpr] ++
                  (if doValidate then [Statement.Validate (.Local tmpLoc) false] else []) ++
                  [Statement.StorageLive retLoc]
                let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
                blocksMap := (blocksMap.insert afterBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName nextBlock⟩
                  kind := blkKind
                }).2
                let uwBb? ← match unwindBlock with
                  | none => pure none
                  | some u =>
                    let uwBbId := nextBid
                    nextBid := nextBid + 1
                    let uwBb : BbName := ⟨mkName uwBbId⟩
                    let uwKind : BbKind :=
                      match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                      | some (_, ublk) => ublk.kind
                      | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                    blocksMap := (blocksMap.insert uwBb {
                      statements := deadStmts
                      terminator := .Goto ⟨mkName u⟩
                      kind := uwKind
                    }).2
                    pure (some uwBb)
                let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                  [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
                  (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
                cur := st2
                pure dropTerm
              else
                let discPlaces ← colPlace place
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                  mStmts := mStmts ++ [Statement.PlaceMention mDp]
                  cur := stD
                let mk ← resolveMetaKind? T bundle env ty
                let rawPtrTy : PtrType := .Raw mk
                let (mPlace, _, st1) ← lowerPlaceCore? T bundle env place cur psub nr true ltrees
                cur := st1
                mStmts := mStmts ++ [Statement.StorageLive retLoc]
                let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
                blocksMap := (blocksMap.insert afterBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName nextBlock⟩
                  kind := blkKind
                }).2
                let uwBb? ← match unwindBlock with
                  | none => pure none
                  | some u =>
                    let uwBbId := nextBid
                    nextBid := nextBid + 1
                    let uwBb : BbName := ⟨mkName uwBbId⟩
                    let uwKind : BbKind :=
                      match blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                      | some (_, ublk) => ublk.kind
                      | none => match blkKind with | .Regular => .Cleanup | _ => .Terminate
                    blocksMap := (blocksMap.insert uwBb {
                      statements := deadStmts
                      terminator := .Goto ⟨mkName u⟩
                      kind := uwKind
                    }).2
                    pure (some uwBb)
                let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                  [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
                  (some afterBb) uwBb? cur eff calleeCyclicArgs cgids cyclicGraph?
                cur := st2
                pure dropTerm
          | .Call callee _ args ret nextOpt _ => do
            let rc ← resolveCalleeFull? T bundle env callee
            match rc with
            | .noopDestruct =>
              match args with
              | [.ByValue (.AddrOf p _)] =>
                let discPlaces ← colPlace p
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                  mStmts := mStmts ++ [Statement.PlaceMention mDp]
                  cur := stD
                let (mP, _, st1) ← lowerPlaceCore? T bundle env p cur psub nr true ltrees
                cur := st1
                mStmts := mStmts ++ [Statement.PlaceMention mP]
              | _ => pure ()
              let retDiscPlaces ← colPlace ret
              for dp in retDiscPlaces do
                let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                mStmts := mStmts ++ [Statement.PlaceMention mDp]
                cur := stD
              let (mRet, stR) ← lowerPlace? T bundle env ret cur psub nr ltrees
              cur := stR
              if peTyFn localsMap mRet == some unitTy then
                mStmts := mStmts ++ [Statement.Assign mRet (ValueExpr.Tuple [] unitTy)]
              pure (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
            | _ =>
              let discPlaces ← colTerm term
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
                mStmts := mStmts ++ [Statement.PlaceMention mDp]
                cur := stD
              let (mt, st'') ← lowerTerm? T bundle env term cur psub eff nr cgids cyclicGraph? ltrees
              cur := st''
              pure mt
          | _ => do
            let discPlaces ← colTerm term
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle env dp cur psub nr ltrees
              mStmts := mStmts ++ [Statement.PlaceMention mDp]
              cur := stD
            let (mt, st'') ← lowerTerm? T bundle env term cur psub eff nr cgids cyclicGraph? ltrees
            cur := st''
            pure mt
        return ForInStep.yield (localsMap, cur, nextLid, nextBid, (blocksMap.insert ⟨mkName bid⟩ { statements := mStmts, terminator := mTerm, kind := blkKind }).2)) stp := by
  intro hterm
  cases term with
  | Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads =>
    dsimp only at hterm ⊢
    refine poly_fn_drop_step_wl T bundle env blocks psub eff nr cgids cyclicGraph? ltrees hd
      stp bid blkKind q sIn m0 place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
      colPlace mentionsNr hInW ?_
    exact hterm
  | Call callee cc args ret nextOpt uwOpt =>
    dsimp only at hterm ⊢
    obtain ⟨rc, hrc, hterm⟩ := except_bind_ok hterm
    rw [hrc]
    dsimp only [bind, Except.bind] at hterm ⊢
    try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
    cases rc with
    | noopDestruct =>
      cases args with
      | nil => close_noop_ret_tail_wl T, bundle, env, ret, psub, nr, ltrees, q, peTyFn, hInW, hd, stp, hterm
      | cons a rest =>
        cases a with
        | InPlace _ => close_noop_ret_tail_wl T, bundle, env, ret, psub, nr, ltrees, q, peTyFn, hInW, hd, stp, hterm
        | ByValue v =>
          cases v with
          | AddrOf p _ =>
            cases rest with
            | nil =>
              dsimp only [pure, Except.pure, bind, Except.bind] at hterm ⊢
              refine match_stp_and_imp hInW ?_
              apply disc_places_bind_stp_wl T bundle env psub nr ltrees hd (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) stp (h := hterm)
              intro resDp _ htermP0
              obtain ⟨⟨mP, poTree, st1⟩, hlc, htermP1⟩ := except_bind_ok htermP0
              have hlcW := lowerPlaceCore?_worklist_step T bundle env p resDp.1 st1 mP poTree psub nr true ltrees hd hlc
              rw [hlcW.2]
              close_noop_ret_tail_wl T, bundle, env, ret, psub, nr, ltrees, q, peTyFn, hlcW.1, hd, stp, htermP1
            | cons _ _ => close_noop_ret_tail_wl T, bundle, env, ret, psub, nr, ltrees, q, peTyFn, hInW, hd, stp, hterm
          | _ =>
            all_goals (close_noop_ret_tail_wl T, bundle, env, ret, psub, nr, ltrees, q, peTyFn, hInW, hd, stp, hterm)
    | _ =>
      all_goals (
        dsimp only [pure, Except.pure, bind, Except.bind] at hterm ⊢
        refine close_call_lowerTerm_thm T bundle env (PolyTerminator.Call callee cc args ret nextOpt uwOpt)
          psub eff nr cgids cyclicGraph? ltrees hd
          (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) stp q.2.1 sIn m0
          (fun stmts mt st'' => (q.1, st'', q.2.2.1, q.2.2.2.1, (q.2.2.2.2.insert ⟨mkName bid⟩ { statements := stmts, terminator := mt, kind := blkKind }).2))
          _ hInW (fun _ _ _ => ⟨rfl, rfl⟩) ?_
        exact hterm)
  | _ =>
    all_goals (
      dsimp only [pure, Except.pure, bind, Except.bind] at hterm ⊢
      split at hterm
      · cases hterm
      · rename_i discPlaces hcol
        try rw [hcol]
        try dsimp only at hterm ⊢
        split at hterm
        · cases hterm
        · rename_i resDp hfor
          have hDpW := disc_places_wl T bundle env psub nr ltrees discPlaces sIn resDp.1 m0 resDp.2 hd hfor
          erw [hDpW.2]
          try dsimp only at hterm ⊢
          split at hterm
          · cases hterm
          · rename_i mtSt hlt
            have hltW := lowerTerm?_worklist_step T bundle env _ resDp.1 mtSt.2 mtSt.1 psub eff nr cgids ltrees (cyclicGraph? := cyclicGraph?) hd hlt
            erw [hltW.2]
            try dsimp only at hterm ⊢
            cases except_pure_ok_eq hterm
            dsimp only [forInStepWlGoal]
            exact ⟨WorklistStepInv.trans hInW (WorklistStepInv.trans hDpW.1 hltW.1), rfl⟩)

private theorem poly_fn_stmt_if_step_wl (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (psub : List (Nat × GlobalName × Ty)) (nr : Std.HashSet Nat)
    (ltrees : List (Nat × PointeeOnlyTree)) (hd : MonoKey × FnName)
    (skipStmt : Bool) (colStmt : PolyStatement → Except String (List PolyPlaceExpr))
    (peTy : PlaceExpr → Option Ty) (s : PolyStatement)
    (qS : MonoState) (mQ : List Statement) (stp : ForInStep (MonoState × List Statement))
    (h : (if !skipStmt then do
        let discPlaces ← colStmt s
        let resDp ← ForIn.forIn discPlaces (qS, mQ) (fun dp __s => do
          let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
          return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
        let (ms, st') : Statement × MonoState ← match s with
          | .Assign dest (.GetDiscriminant place (some ptId)) => do
            let mPt ← resolvePolyTy? T bundle env ptId
            match mPt with
            | .Enum _ enumDiscTy _ _ _ =>
              let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
              match peTy mDest with
              | some (.Int destIt) =>
                if destIt != enumDiscTy then
                  let (mPlace, st2) ← lowerPlace? T bundle env place st1 psub nr ltrees
                  pure (Statement.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)), st2)
                else
                  lowerStmt? T bundle env s resDp.1 psub nr ltrees
              | _ =>
                lowerStmt? T bundle env s resDp.1 psub nr ltrees
            | _ =>
              let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
              if peTy mDest == some unitTy then
                pure (Statement.Assign mDest (.Tuple [] unitTy), st1)
              else
                let destIntTy := match peTy mDest with
                  | some (.Int it) => it
                  | _ => u8IntTy
                pure (Statement.Assign mDest (.Constant (.Int 0) (.Int destIntTy)), st1)
          | _ => lowerStmt? T bundle env s resDp.1 psub nr ltrees
        return ForInStep.yield (st', resDp.2 ++ [ms])
      else
        pure (ForInStep.yield (qS, mQ))) = .ok stp) :
    forInStepWlGoal Prod.fst (fun p => (withWlHead hd p.1, p.2)) qS
      (if !skipStmt then do
        let discPlaces ← colStmt s
        let resDp ← ForIn.forIn discPlaces (withWlHead hd qS, mQ) (fun dp __s => do
          let (mDp, stD) ← lowerPlace? T bundle env dp __s.1 psub nr ltrees
          return ForInStep.yield (stD, __s.2 ++ [Statement.PlaceMention mDp]))
        let (ms, st') : Statement × MonoState ← match s with
          | .Assign dest (.GetDiscriminant place (some ptId)) => do
            let mPt ← resolvePolyTy? T bundle env ptId
            match mPt with
            | .Enum _ enumDiscTy _ _ _ =>
              let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
              match peTy mDest with
              | some (.Int destIt) =>
                if destIt != enumDiscTy then
                  let (mPlace, st2) ← lowerPlace? T bundle env place st1 psub nr ltrees
                  pure (Statement.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)), st2)
                else
                  lowerStmt? T bundle env s resDp.1 psub nr ltrees
              | _ =>
                lowerStmt? T bundle env s resDp.1 psub nr ltrees
            | _ =>
              let (mDest, st1) ← lowerPlace? T bundle env dest resDp.1 psub nr ltrees
              if peTy mDest == some unitTy then
                pure (Statement.Assign mDest (.Tuple [] unitTy), st1)
              else
                let destIntTy := match peTy mDest with
                  | some (.Int it) => it
                  | _ => u8IntTy
                pure (Statement.Assign mDest (.Constant (.Int 0) (.Int destIntTy)), st1)
          | _ => lowerStmt? T bundle env s resDp.1 psub nr ltrees
        return ForInStep.yield (st', resDp.2 ++ [ms])
      else
        pure (ForInStep.yield (withWlHead hd qS, mQ))) stp := by
  cases hsk : !skipStmt
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h
    dsimp only [forInStepWlGoal]
    exact ⟨WorklistStepInv.refl qS, rfl⟩
  · simp only [hsk, ↓reduceIte] at h ⊢
    exact poly_fn_stmt_step_wl T bundle env psub nr ltrees hd peTy colStmt s qS mQ stp h

private theorem poly_fn_blocks_loop_wl (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey)
    (localsMap0 : SpecMap LocalName Ty) (cur0 : MonoState)
    (psub : List (Nat × GlobalName × Ty)) (eff : Bool) (nr : Std.HashSet Nat)
    (cyclicGraph? : Option StaticDepGraph) (ltrees : List (Nat × PointeeOnlyTree))
    (colStmt : PolyStatement → Except String (List PolyPlaceExpr))
    (colPlace : PolyPlaceExpr → Except String (List PolyPlaceExpr))
    (colTerm : PolyTerminator → Except String (List PolyPlaceExpr))
    (peTyFn : SpecMap LocalName Ty → PlaceExpr → Option Ty)
    (mentionsNr : PolyPlaceExpr → Bool)
    (fn : Function) (st' : MonoState) (hd : MonoKey × FnName)
    (h : ((do
      let mut localsMap := localsMap0
      let mut cur := cur0
      let maxArgRet := pfun.args.foldl max pfun.ret
      let mut nextLid := 1 + pfun.locals.foldl (fun m p => max m p.1) maxArgRet
      let mut nextBid := 1 + pfun.blocks.foldl (fun m p => max m p.1) pfun.start
      let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
      for (bid, blk) in pfun.blocks do
        let mut mStmts : List Statement := []
        for s in blk.statements do
          let skipStmt := match s with
            | .StorageLive loc | .StorageDead loc => psub.any (·.1 == loc)
            | .Validate p fnEntry =>
              (!nr.isEmpty && mentionsNr p) ||
              (!fnEntry && match p with
                | .Local lid =>
                  match localsMap.get ⟨mkName lid⟩ with
                  | some lty => !tyNeedsValidate lty
                  | none => false
                | _ => false)
            | _ => false
          if !skipStmt then
            let discPlaces ← colStmt s
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let (ms, st') ← match s with
              | .Assign dest (.GetDiscriminant place (some ptId)) => do
                let mPt ← resolvePolyTy? T bundle key.env ptId
                match mPt with
                | .Enum _ enumDiscTy _ _ _ =>
                  let (mDest, st1) ← lowerPlace? T bundle key.env dest cur psub nr ltrees
                  match peTyFn localsMap mDest with
                  | some (.Int destIt) =>
                    if destIt != enumDiscTy then
                      let (mPlace, st2) ← lowerPlace? T bundle key.env place st1 psub nr ltrees
                      pure (.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)), st2)
                    else
                      lowerStmt? T bundle key.env s cur psub nr ltrees
                  | _ =>
                    lowerStmt? T bundle key.env s cur psub nr ltrees
                | _ =>
                  let (mDest, st1) ← lowerPlace? T bundle key.env dest cur psub nr ltrees
                  if peTyFn localsMap mDest == some unitTy then
                    pure (.Assign mDest (.Tuple [] unitTy), st1)
                  else
                    let destIntTy := match peTyFn localsMap mDest with
                      | some (.Int it) => it
                      | _ => u8IntTy
                    pure (.Assign mDest (.Constant (.Int 0) (.Int destIntTy)), st1)
              | _ => lowerStmt? T bundle key.env s cur psub nr ltrees
            mStmts := mStmts ++ [ms]
            cur := st'
        let mTerm : Terminator ← match blk.terminator with
          | .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads => do
            let resolvedCallee ← resolveCalleeFull? T bundle key.env callee
            let needsDrop ← dropCalleeNeedsDrop? T bundle key.env callee resolvedCallee
            let placeDeadStmts : List Statement :=
              (placeDeads.filter fun l => !psub.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
            if !needsDrop then
              let discPlaces ← colPlace place
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                mStmts := mStmts ++ [.PlaceMention mDp]
                cur := stD
              let (mPlace, _, st1) ← lowerPlaceCore? T bundle key.env place cur psub nr true ltrees
              cur := st1
              mStmts := mStmts ++ (.PlaceMention mPlace :: placeDeadStmts)
              pure (.Goto ⟨mkName nextBlock⟩)
            else
              let needStage : Bool ← match packAlign? with
                | some packN =>
                  let r ← resolvePoly? T bundle key.env ty true
                  match r.pointee.layout with
                  | .Sized _ al => pure (al.bytes.toNat > packN)
                  | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
                | none => pure false
              let retLocId := nextLid
              nextLid := nextLid + 1
              let retLoc : LocalName := ⟨mkName retLocId⟩
              localsMap := (localsMap.insert retLoc unitTy).2
              let afterBbId := nextBid
              nextBid := nextBid + 1
              let afterBb : BbName := ⟨mkName afterBbId⟩
              let dropMentionsCyclic : Bool :=
                !nr.isEmpty &&
                (mentionsNr place ||
                  match packedSub? with
                  | some (base, _, _) => mentionsNr base
                  | none => false)
              let calleeCyclicArgs : List Nat := if dropMentionsCyclic then [0] else []
              if needStage then
                let mTy ← resolvePolyTy? T bundle key.env ty
                let some (.Sized _ _) := mTy.layout? T
                  | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
                let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
                let tmpLocId := nextLid
                nextLid := nextLid + 1
                let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
                localsMap := (localsMap.insert tmpLoc mTy).2
                let stageLoadExpr : ValueExpr ← match packedSub? with
                  | some (base, fromIdx, count) =>
                    let discPlaces ← colPlace base
                    for dp in discPlaces do
                      let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                      mStmts := mStmts ++ [.PlaceMention mDp]
                      cur := stD
                    let (mBase, st1) ← lowerPlace? T bundle key.env base cur psub nr ltrees
                    cur := st1
                    let usizeTy : Ty := .Int (IntType.usizeTy T)
                    let elemLoads := (List.range count).map fun i =>
                      ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy))
                    pure (ValueExpr.Tuple elemLoads mTy)
                  | none =>
                    let discPlaces ← colPlace place
                    for dp in discPlaces do
                      let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                      mStmts := mStmts ++ [.PlaceMention mDp]
                      cur := stD
                    let (mPlace, st1) ← lowerPlace? T bundle key.env place cur psub nr ltrees
                    cur := st1
                    pure (ValueExpr.Load mPlace)
                let doValidate := tyNeedsValidate mTy && !dropMentionsCyclic
                mStmts := mStmts ++
                  [Statement.StorageLive tmpLoc, Statement.Assign (.Local tmpLoc) stageLoadExpr] ++
                  (if doValidate then [Statement.Validate (.Local tmpLoc) false] else []) ++
                  [Statement.StorageLive retLoc]
                let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
                blocksMap := (blocksMap.insert afterBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName nextBlock⟩
                  kind := blk.kind
                }).2
                let uwBb? ← match unwindBlock with
                  | none => pure none
                  | some u =>
                    let uwBbId := nextBid
                    nextBid := nextBid + 1
                    let uwBb : BbName := ⟨mkName uwBbId⟩
                    let uwKind : BbKind :=
                      match pfun.blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                      | some (_, ublk) => ublk.kind
                      | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                    blocksMap := (blocksMap.insert uwBb {
                      statements := deadStmts
                      terminator := .Goto ⟨mkName u⟩
                      kind := uwKind
                    }).2
                    pure (some uwBb)
                let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                  [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
                  (some afterBb) uwBb? cur eff calleeCyclicArgs key.cyclicGids cyclicGraph?
                cur := st2
                pure dropTerm
              else
                let discPlaces ← colPlace place
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let mk ← resolveMetaKind? T bundle key.env ty
                let rawPtrTy : PtrType := .Raw mk
                let (mPlace, _, st1) ← lowerPlaceCore? T bundle key.env place cur psub nr true ltrees
                cur := st1
                mStmts := mStmts ++ [Statement.StorageLive retLoc]
                let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
                blocksMap := (blocksMap.insert afterBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName nextBlock⟩
                  kind := blk.kind
                }).2
                let uwBb? ← match unwindBlock with
                  | none => pure none
                  | some u =>
                    let uwBbId := nextBid
                    nextBid := nextBid + 1
                    let uwBb : BbName := ⟨mkName uwBbId⟩
                    let uwKind : BbKind :=
                      match pfun.blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                      | some (_, ublk) => ublk.kind
                      | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                    blocksMap := (blocksMap.insert uwBb {
                      statements := deadStmts
                      terminator := .Goto ⟨mkName u⟩
                      kind := uwKind
                    }).2
                    pure (some uwBb)
                let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                  [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
                  (some afterBb) uwBb? cur eff calleeCyclicArgs key.cyclicGids cyclicGraph?
                cur := st2
                pure dropTerm
          | .Call callee _ args ret nextOpt _ => do
            let rc ← resolveCalleeFull? T bundle key.env callee
            match rc with
            | .noopDestruct =>
              match args with
              | [.ByValue (.AddrOf p _)] =>
                let discPlaces ← colPlace p
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let (mP, _, st1) ← lowerPlaceCore? T bundle key.env p cur psub nr true ltrees
                cur := st1
                mStmts := mStmts ++ [.PlaceMention mP]
              | _ => pure ()
              let retDiscPlaces ← colPlace ret
              for dp in retDiscPlaces do
                let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                mStmts := mStmts ++ [.PlaceMention mDp]
                cur := stD
              let (mRet, stR) ← lowerPlace? T bundle key.env ret cur psub nr ltrees
              cur := stR
              if peTyFn localsMap mRet == some unitTy then
                mStmts := mStmts ++ [.Assign mRet (.Tuple [] unitTy)]
              pure (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
            | _ =>
              let discPlaces ← colTerm blk.terminator
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                mStmts := mStmts ++ [.PlaceMention mDp]
                cur := stD
              let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur psub
                eff nr key.cyclicGids cyclicGraph? ltrees
              cur := st''
              pure mt
          | _ => do
            let discPlaces ← colTerm blk.terminator
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur psub
              eff nr key.cyclicGids cyclicGraph? ltrees
            cur := st''
            pure mt
        blocksMap := (blocksMap.insert ⟨mkName bid⟩ {
          statements := mStmts
          terminator := mTerm
          kind := blk.kind
        }).2
      let mut startBb : BbName := ⟨mkName pfun.start⟩
      if pfun.constInitKind == .ConstOrPromoted then
        let retLocal : LocalName := ⟨mkName pfun.ret⟩
        let some retTy := localsMap.get retLocal
          | throw s!"const/promoted initializer `{pfun.name}` missing return local #{pfun.ret}"
        let (retBufName, flagName, _, cur1) ← ensureConstInitCache? T pfun key retTy cur
        cur := cur1
        let flagTmpLoc : LocalName := ⟨mkName nextLid⟩
        let unitTmpLoc : LocalName := ⟨mkName (nextLid + 1)⟩
        nextLid := nextLid + 2
        let entryBb : BbName := ⟨mkName nextBid⟩
        let checkBb : BbName := ⟨mkName (nextBid + 1)⟩
        let goBb : BbName := ⟨mkName (nextBid + 2)⟩
        let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
        let doneRetBb : BbName := ⟨mkName (nextBid + 4)⟩
        let cachedBb : BbName := ⟨mkName (nextBid + 5)⟩
        nextBid := nextBid + 6
        localsMap := ((localsMap.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
        let rawPtrTy : Ty := .Ptr (.Raw .None)
        let retBufPtrExpr : ValueExpr :=
          .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
        let flagPtrExpr : ValueExpr :=
          .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
        let retBufPlace : PlaceExpr := .Deref retBufPtrExpr retTy
        let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
        let blocksRewritten := blocksMap.entries.foldl (fun acc (bn, b) =>
          let b' := match b.terminator with
            | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
            | _ => b
          (acc.insert bn b').2) SpecMap.empty
        let extraBlks : List (BbName × BasicBlock) := [
          (entryBb, {
            statements := [.StorageLive flagTmpLoc]
            terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some checkBb)
            kind := .Regular
          }),
          (checkBb, {
            statements := []
            terminator := .Switch (.Load (.Local flagTmpLoc))
              ((SpecMap.empty.insert 0 goBb).2) cachedBb
            kind := .Regular
          }),
          (goBb, {
            statements := [.StorageDead flagTmpLoc]
            terminator := .Goto ⟨mkName pfun.start⟩
            kind := .Regular
          }),
          (storeRetBb, {
            statements := [.Assign retBufPlace (.Load (.Local retLocal)), .StorageLive unitTmpLoc]
            terminator := .Intrinsic .AtomicStore [flagPtrExpr, constU8 1] (.Local unitTmpLoc) (some doneRetBb)
            kind := .Regular
          }),
          (doneRetBb, {
            statements := [.StorageDead unitTmpLoc]
            terminator := .Return
            kind := .Regular
          }),
          (cachedBb, {
            statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load retBufPlace)]
            terminator := .Return
            kind := .Regular
          })
        ]
        blocksMap := extraBlks.foldl (fun acc (bn, b) => (acc.insert bn b).2) blocksRewritten
        startBb := entryBb
      return ({
        locals := localsMap
        args := pfun.args.map (fun l => ⟨mkName l⟩)
        ret := ⟨mkName pfun.ret⟩
        calling_convention := pfun.callingConvention
        blocks := blocksMap
        start := startBb
        implicit_writes := pfun.implicitWrites
      }, cur)) : Except String (Function × MonoState)) = .ok (fn, st')) :
    WorklistStepInv cur0 st' ∧
    ((do
      let mut localsMap := localsMap0
      let mut cur := withWlHead hd cur0
      let maxArgRet := pfun.args.foldl max pfun.ret
      let mut nextLid := 1 + pfun.locals.foldl (fun m p => max m p.1) maxArgRet
      let mut nextBid := 1 + pfun.blocks.foldl (fun m p => max m p.1) pfun.start
      let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
      for (bid, blk) in pfun.blocks do
        let mut mStmts : List Statement := []
        for s in blk.statements do
          let skipStmt := match s with
            | .StorageLive loc | .StorageDead loc => psub.any (·.1 == loc)
            | .Validate p fnEntry =>
              (!nr.isEmpty && mentionsNr p) ||
              (!fnEntry && match p with
                | .Local lid =>
                  match localsMap.get ⟨mkName lid⟩ with
                  | some lty => !tyNeedsValidate lty
                  | none => false
                | _ => false)
            | _ => false
          if !skipStmt then
            let discPlaces ← colStmt s
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let (ms, st') ← match s with
              | .Assign dest (.GetDiscriminant place (some ptId)) => do
                let mPt ← resolvePolyTy? T bundle key.env ptId
                match mPt with
                | .Enum _ enumDiscTy _ _ _ =>
                  let (mDest, st1) ← lowerPlace? T bundle key.env dest cur psub nr ltrees
                  match peTyFn localsMap mDest with
                  | some (.Int destIt) =>
                    if destIt != enumDiscTy then
                      let (mPlace, st2) ← lowerPlace? T bundle key.env place st1 psub nr ltrees
                      pure (.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)), st2)
                    else
                      lowerStmt? T bundle key.env s cur psub nr ltrees
                  | _ =>
                    lowerStmt? T bundle key.env s cur psub nr ltrees
                | _ =>
                  let (mDest, st1) ← lowerPlace? T bundle key.env dest cur psub nr ltrees
                  if peTyFn localsMap mDest == some unitTy then
                    pure (.Assign mDest (.Tuple [] unitTy), st1)
                  else
                    let destIntTy := match peTyFn localsMap mDest with
                      | some (.Int it) => it
                      | _ => u8IntTy
                    pure (.Assign mDest (.Constant (.Int 0) (.Int destIntTy)), st1)
              | _ => lowerStmt? T bundle key.env s cur psub nr ltrees
            mStmts := mStmts ++ [ms]
            cur := st'
        let mTerm : Terminator ← match blk.terminator with
          | .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads => do
            let resolvedCallee ← resolveCalleeFull? T bundle key.env callee
            let needsDrop ← dropCalleeNeedsDrop? T bundle key.env callee resolvedCallee
            let placeDeadStmts : List Statement :=
              (placeDeads.filter fun l => !psub.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
            if !needsDrop then
              let discPlaces ← colPlace place
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                mStmts := mStmts ++ [.PlaceMention mDp]
                cur := stD
              let (mPlace, _, st1) ← lowerPlaceCore? T bundle key.env place cur psub nr true ltrees
              cur := st1
              mStmts := mStmts ++ (.PlaceMention mPlace :: placeDeadStmts)
              pure (.Goto ⟨mkName nextBlock⟩)
            else
              let needStage : Bool ← match packAlign? with
                | some packN =>
                  let r ← resolvePoly? T bundle key.env ty true
                  match r.pointee.layout with
                  | .Sized _ al => pure (al.bytes.toNat > packN)
                  | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
                | none => pure false
              let retLocId := nextLid
              nextLid := nextLid + 1
              let retLoc : LocalName := ⟨mkName retLocId⟩
              localsMap := (localsMap.insert retLoc unitTy).2
              let afterBbId := nextBid
              nextBid := nextBid + 1
              let afterBb : BbName := ⟨mkName afterBbId⟩
              let dropMentionsCyclic : Bool :=
                !nr.isEmpty &&
                (mentionsNr place ||
                  match packedSub? with
                  | some (base, _, _) => mentionsNr base
                  | none => false)
              let calleeCyclicArgs : List Nat := if dropMentionsCyclic then [0] else []
              if needStage then
                let mTy ← resolvePolyTy? T bundle key.env ty
                let some (.Sized _ _) := mTy.layout? T
                  | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
                let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
                let tmpLocId := nextLid
                nextLid := nextLid + 1
                let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
                localsMap := (localsMap.insert tmpLoc mTy).2
                let stageLoadExpr : ValueExpr ← match packedSub? with
                  | some (base, fromIdx, count) =>
                    let discPlaces ← colPlace base
                    for dp in discPlaces do
                      let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                      mStmts := mStmts ++ [.PlaceMention mDp]
                      cur := stD
                    let (mBase, st1) ← lowerPlace? T bundle key.env base cur psub nr ltrees
                    cur := st1
                    let usizeTy : Ty := .Int (IntType.usizeTy T)
                    let elemLoads := (List.range count).map fun i =>
                      ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy))
                    pure (ValueExpr.Tuple elemLoads mTy)
                  | none =>
                    let discPlaces ← colPlace place
                    for dp in discPlaces do
                      let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                      mStmts := mStmts ++ [.PlaceMention mDp]
                      cur := stD
                    let (mPlace, st1) ← lowerPlace? T bundle key.env place cur psub nr ltrees
                    cur := st1
                    pure (ValueExpr.Load mPlace)
                let doValidate := tyNeedsValidate mTy && !dropMentionsCyclic
                mStmts := mStmts ++
                  [Statement.StorageLive tmpLoc, Statement.Assign (.Local tmpLoc) stageLoadExpr] ++
                  (if doValidate then [Statement.Validate (.Local tmpLoc) false] else []) ++
                  [Statement.StorageLive retLoc]
                let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
                blocksMap := (blocksMap.insert afterBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName nextBlock⟩
                  kind := blk.kind
                }).2
                let uwBb? ← match unwindBlock with
                  | none => pure none
                  | some u =>
                    let uwBbId := nextBid
                    nextBid := nextBid + 1
                    let uwBb : BbName := ⟨mkName uwBbId⟩
                    let uwKind : BbKind :=
                      match pfun.blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                      | some (_, ublk) => ublk.kind
                      | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                    blocksMap := (blocksMap.insert uwBb {
                      statements := deadStmts
                      terminator := .Goto ⟨mkName u⟩
                      kind := uwKind
                    }).2
                    pure (some uwBb)
                let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                  [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
                  (some afterBb) uwBb? cur eff calleeCyclicArgs key.cyclicGids cyclicGraph?
                cur := st2
                pure dropTerm
              else
                let discPlaces ← colPlace place
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let mk ← resolveMetaKind? T bundle key.env ty
                let rawPtrTy : PtrType := .Raw mk
                let (mPlace, _, st1) ← lowerPlaceCore? T bundle key.env place cur psub nr true ltrees
                cur := st1
                mStmts := mStmts ++ [Statement.StorageLive retLoc]
                let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
                blocksMap := (blocksMap.insert afterBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName nextBlock⟩
                  kind := blk.kind
                }).2
                let uwBb? ← match unwindBlock with
                  | none => pure none
                  | some u =>
                    let uwBbId := nextBid
                    nextBid := nextBid + 1
                    let uwBb : BbName := ⟨mkName uwBbId⟩
                    let uwKind : BbKind :=
                      match pfun.blocks.find? (fun (p : Nat × PolyBasicBlock) => p.1 == u) with
                      | some (_, ublk) => ublk.kind
                      | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                    blocksMap := (blocksMap.insert uwBb {
                      statements := deadStmts
                      terminator := .Goto ⟨mkName u⟩
                      kind := uwKind
                    }).2
                    pure (some uwBb)
                let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
                  [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
                  (some afterBb) uwBb? cur eff calleeCyclicArgs key.cyclicGids cyclicGraph?
                cur := st2
                pure dropTerm
          | .Call callee _ args ret nextOpt _ => do
            let rc ← resolveCalleeFull? T bundle key.env callee
            match rc with
            | .noopDestruct =>
              match args with
              | [.ByValue (.AddrOf p _)] =>
                let discPlaces ← colPlace p
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let (mP, _, st1) ← lowerPlaceCore? T bundle key.env p cur psub nr true ltrees
                cur := st1
                mStmts := mStmts ++ [.PlaceMention mP]
              | _ => pure ()
              let retDiscPlaces ← colPlace ret
              for dp in retDiscPlaces do
                let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                mStmts := mStmts ++ [.PlaceMention mDp]
                cur := stD
              let (mRet, stR) ← lowerPlace? T bundle key.env ret cur psub nr ltrees
              cur := stR
              if peTyFn localsMap mRet == some unitTy then
                mStmts := mStmts ++ [.Assign mRet (.Tuple [] unitTy)]
              pure (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
            | _ =>
              let discPlaces ← colTerm blk.terminator
              for dp in discPlaces do
                let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
                mStmts := mStmts ++ [.PlaceMention mDp]
                cur := stD
              let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur psub
                eff nr key.cyclicGids cyclicGraph? ltrees
              cur := st''
              pure mt
          | _ => do
            let discPlaces ← colTerm blk.terminator
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur psub nr ltrees
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur psub
              eff nr key.cyclicGids cyclicGraph? ltrees
            cur := st''
            pure mt
        blocksMap := (blocksMap.insert ⟨mkName bid⟩ {
          statements := mStmts
          terminator := mTerm
          kind := blk.kind
        }).2
      let mut startBb : BbName := ⟨mkName pfun.start⟩
      if pfun.constInitKind == .ConstOrPromoted then
        let retLocal : LocalName := ⟨mkName pfun.ret⟩
        let some retTy := localsMap.get retLocal
          | throw s!"const/promoted initializer `{pfun.name}` missing return local #{pfun.ret}"
        let (retBufName, flagName, _, cur1) ← ensureConstInitCache? T pfun key retTy cur
        cur := cur1
        let flagTmpLoc : LocalName := ⟨mkName nextLid⟩
        let unitTmpLoc : LocalName := ⟨mkName (nextLid + 1)⟩
        nextLid := nextLid + 2
        let entryBb : BbName := ⟨mkName nextBid⟩
        let checkBb : BbName := ⟨mkName (nextBid + 1)⟩
        let goBb : BbName := ⟨mkName (nextBid + 2)⟩
        let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
        let doneRetBb : BbName := ⟨mkName (nextBid + 4)⟩
        let cachedBb : BbName := ⟨mkName (nextBid + 5)⟩
        nextBid := nextBid + 6
        localsMap := ((localsMap.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
        let rawPtrTy : Ty := .Ptr (.Raw .None)
        let retBufPtrExpr : ValueExpr :=
          .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
        let flagPtrExpr : ValueExpr :=
          .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
        let retBufPlace : PlaceExpr := .Deref retBufPtrExpr retTy
        let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
        let blocksRewritten := blocksMap.entries.foldl (fun acc (bn, b) =>
          let b' := match b.terminator with
            | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
            | _ => b
          (acc.insert bn b').2) SpecMap.empty
        let extraBlks : List (BbName × BasicBlock) := [
          (entryBb, {
            statements := [.StorageLive flagTmpLoc]
            terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some checkBb)
            kind := .Regular
          }),
          (checkBb, {
            statements := []
            terminator := .Switch (.Load (.Local flagTmpLoc))
              ((SpecMap.empty.insert 0 goBb).2) cachedBb
            kind := .Regular
          }),
          (goBb, {
            statements := [.StorageDead flagTmpLoc]
            terminator := .Goto ⟨mkName pfun.start⟩
            kind := .Regular
          }),
          (storeRetBb, {
            statements := [.Assign retBufPlace (.Load (.Local retLocal)), .StorageLive unitTmpLoc]
            terminator := .Intrinsic .AtomicStore [flagPtrExpr, constU8 1] (.Local unitTmpLoc) (some doneRetBb)
            kind := .Regular
          }),
          (doneRetBb, {
            statements := [.StorageDead unitTmpLoc]
            terminator := .Return
            kind := .Regular
          }),
          (cachedBb, {
            statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load retBufPlace)]
            terminator := .Return
            kind := .Regular
          })
        ]
        blocksMap := extraBlks.foldl (fun acc (bn, b) => (acc.insert bn b).2) blocksRewritten
        startBb := entryBb
      return ({
        locals := localsMap
        args := pfun.args.map (fun l => ⟨mkName l⟩)
        ret := ⟨mkName pfun.ret⟩
        calling_convention := pfun.callingConvention
        blocks := blocksMap
        start := startBb
        implicit_writes := pfun.implicitWrites
      }, cur)) : Except String (Function × MonoState)) = .ok (fn, withWlHead hd st') := by
  dsimp only at h ⊢
  obtain ⟨resOuter, hforOuter, hret⟩ := except_bind_ok h
  have hforW := list_forIn_wl_gen pfun.blocks
    (fun q => q.2.1) (fun q => (q.1, withWlHead hd q.2.1, q.2.2)) _
    (fun x _ q stp hstp => by
      try dsimp only at hstp ⊢
      obtain ⟨resIn, hforIn, hterm⟩ := except_bind_ok hstp
      have hInW := list_forIn_worklist_step_goal x.2.statements _ hd (fun st_s _ qS mQ sstep hsstep => by
          try dsimp only at hsstep ⊢
          exact poly_fn_stmt_if_step_wl T bundle key.env psub nr ltrees hd _ _ _ st_s qS mQ sstep hsstep)
          q.2.1 resIn.1 [] resIn.2 hforIn
      first | rw [hInW.2] | erw [hInW.2]
      try dsimp only
      try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
      refine poly_fn_blk_term_wl T bundle key.env pfun.blocks psub eff nr key.cyclicGids _ ltrees hd
        stp x.1 x.2.kind x.2.terminator q resIn.1 resIn.2 colPlace colTerm peTyFn mentionsNr hInW.1 ?_
      exact hterm)
      (localsMap0, cur0, _, _, SpecMap.empty) resOuter hforOuter
  dsimp only at hforW
  first | rw [hforW.2] | erw [hforW.2]
  try dsimp only
  try (first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq])
  cases hci : (pfun.constInitKind == ConstInitKind.ConstOrPromoted)
  · simp only [hci, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hret ⊢
    cases hret
    exact ⟨hforW.1, rfl⟩
  · simp only [hci, ↓reduceIte, bind, Except.bind] at hret ⊢
    cases hretL : resOuter.1.get { raw := mkName pfun.ret } with
    | none =>
      rw [hretL] at hret; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hret; cases hret
    | some retTy =>
      rw [hretL] at hret; dsimp only at hret ⊢
      obtain ⟨⟨retBufName, flagName, lockName, cur3⟩, hec, hret⟩ := except_bind_ok hret
      have hecW := ensureConstInitCache?_worklist_step T pfun key retTy resOuter.2.1 cur3
        retBufName flagName lockName hd hec
      rw [hecW.2]
      dsimp only at hret ⊢
      have hret' := except_pure_ok_eq hret; cases hret'
      exact ⟨WorklistStepInv.trans hforW.1 hecW.1, rfl⟩

local macro "close_poly_fn_blk_wl" T:term "," bundle:term "," pfun:term "," localsMap:term "," key:term "," cur0:term "," psub:term "," eff:term "," nr:term "," _cgids:term "," ltrees:term "," hd:ident "," h:ident : tactic => `(tactic| (
  exact poly_fn_blocks_loop_wl $T $bundle $pfun $key $localsMap $cur0 $psub $eff $nr _ $ltrees _ _ _ _ _ _ _ $hd $h))

private theorem ite_not_throw_wl {α : Type} {P : Bool} {W : Prop}
    {msg : String} {k1 k2 : Except String α} {r1 r2 : α}
    (h : (if (!P) = true then (throw msg : Except String α) else k1) = .ok r1)
    (hk : k1 = .ok r1 → W ∧ k2 = .ok r2) :
    W ∧ (if (!P) = true then (throw msg : Except String α) else k2) = .ok r2 := by
  cases hp : P
  · simp only [hp, Bool.not_false, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    cases h
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hk h

private theorem ite_branch_wl {W : Prop} {P : Bool} {α : Type}
    {t1 f1 t2 f2 : Except String α} {r1 r2 : α}
    (h : (if P = true then t1 else f1) = .ok r1)
    (hf : f1 = .ok r1 → W ∧ f2 = .ok r2)
    (ht : t1 = .ok r1 → W ∧ t2 = .ok r2) :
    W ∧ (if P = true then t2 else f2) = .ok r2 := by
  cases hp : P
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hf h
  · simp only [hp, ↓reduceIte] at h ⊢; exact ht h

local macro "close_nr_true_wl" T:term "," bundle:term "," pfun:term "," localsMap:term "," key:term "," cur1:term "," psub:term "," eff:term "," ltrees:term "," hd:ident "," h:ident : tactic => `(tactic| (
  obtain ⟨nr1, hnr1, h'⟩ := except_bind_ok $h
  obtain ⟨⟨noRetagLocals, locConv⟩, hnr2, h'⟩ := except_bind_ok h'
  rw [hnr1]
  try (first | rw [except_ok_bind_eq] | erw [bind_except_ok_eq])
  rw [hnr2]
  try (first | rw [except_ok_bind_eq] | erw [bind_except_ok_eq])
  dsimp only at h' ⊢
  refine ite_not_throw_wl h' fun h' => ?_
  try dsimp only [bind, Except.bind] at h' ⊢
  refine ite_branch_wl h' (fun h' => ?_) (fun h' => ?_)
  · close_poly_fn_blk_wl $T, $bundle, $pfun, $localsMap, $key, $cur1, $psub, $eff,
      noRetagLocals, ($key).cyclicGids, $ltrees, $hd, h'
  · have hwarn := addWarning_worklist_step $cur1
      s!"cyclic static reference initializer `{($pfun).name}` skips Tree Borrows retag on unwritten cyclic-static back-edge pointer"
      $hd
    refine And.imp (WorklistStepInv.trans hwarn.1) id ?_
    rw [hwarn.2]
    close_poly_fn_blk_wl $T, $bundle, $pfun, $localsMap, $key,
      (addWarning $cur1 s!"cyclic static reference initializer `{($pfun).name}` skips Tree Borrows retag on unwritten cyclic-static back-edge pointer"),
      $psub, $eff, noRetagLocals, ($key).cyclicGids, $ltrees, $hd, h'))

local macro "prove_poly_locals_wl" pfun:term "," hd:ident "," hloc:ident : term => `(
  list_forIn_trd_worklist_step ($pfun).locals _ $hd
    (fun x _ b c s stp hstp0 => by
      try dsimp only at hstp0 ⊢
      obtain ⟨mTy, hmTy, hstp1⟩ := except_bind_ok hstp0
      simp only [hmTy, bind, Except.bind]
      by_cases hpo : (mTy.poTree != PointeeOnlyTree.plain) = true <;> (
        try simp only [hpo, ↓reduceIte] at hstp1 ⊢
        try simp only [hpo, Bool.false_eq_true, ↓reduceIte] at hstp1 ⊢
        have hstp1' := except_pure_ok_eq hstp1
        cases hstp1'
        simp only [pure, Except.pure, Except.ok.injEq,
          ForInStep.yield.injEq, Prod.mk.injEq, true_and]
        refine And.imp id id ?_
        clear hstp0 hstp1 hmTy
        generalize (8 : Nat) = fuel
        generalize x.snd = pid
        induction fuel generalizing s pid with
        | zero =>
          conv => lhs; rhs; whnf
          conv => rhs; lhs; whnf
          conv => rhs; rhs; arg 2; whnf
          exact ⟨WorklistStepInv.refl s, rfl⟩
        | succ fuel' ih =>
          conv => lhs; rhs; whnf
          conv => rhs; lhs; whnf
          conv => rhs; rhs; arg 2; whnf
          split
          · exact ⟨WorklistStepInv.refl s, rfl⟩
          · split
            all_goals try exact ⟨WorklistStepInv.refl s, rfl⟩
            all_goals try exact ih s _
            · rename_i pt alloc? _
              have h1 := ih s pt
              cases alloc? with
              | none => exact h1
              | some a =>
                refine ⟨WorklistStepInv.trans h1.1 (ih _ a).1, ?_⟩
                rw [h1.2]; exact (ih _ a).2
            · rename_i declId tArgs _ _ _
              refine list_foldl_wl_step tArgs _ $hd (fun s0 t => ih s0 t) s _ _ ?_
              split
              · split
                · exact addWarning_worklist_step s _ $hd
                · exact ⟨WorklistStepInv.refl s, rfl⟩
              · exact ⟨WorklistStepInv.refl s, rfl⟩))
    SpecMap.empty _ [] _ _ _ $hloc)

private theorem poly_promoted_locals_wl (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (env : MonoEnv)
    (st0 st1 : MonoState) (subs : List (Nat × GlobalName × Ty)) (hd : MonoKey × FnName)
    (hprom : ForIn.forIn pfun.promotedLocals (st0, ([] : List (Nat × GlobalName × Ty)))
      (fun (targetLoc, ptPolyId) (s, (acc : List (Nat × GlobalName × Ty))) => do
      let rPt ← resolvePoly? T bundle env ptPolyId
      let some (.Sized sz al) := rPt.ty.layout? T
        | throw s!"promoted local #{targetLoc} in `{pfun.name}` is not sized: {repr rPt.ty}"
      let bufId := s.nextPromotedGlobalId
      let bufName : GlobalName := ⟨mkName bufId⟩
      let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
      let s' := { s with
        nextPromotedGlobalId := bufId + 1
        promotedGlobals := (bufName, bufGlobal) :: s.promotedGlobals
      }
      pure (ForInStep.yield (s', (targetLoc, bufName, rPt.ty) :: acc))) = .ok (st1, subs)) :
    WorklistStepInv st0 st1 ∧
    ForIn.forIn pfun.promotedLocals (withWlHead hd st0, ([] : List (Nat × GlobalName × Ty)))
      (fun (targetLoc, ptPolyId) (s, (acc : List (Nat × GlobalName × Ty))) => do
      let rPt ← resolvePoly? T bundle env ptPolyId
      let some (.Sized sz al) := rPt.ty.layout? T
        | throw s!"promoted local #{targetLoc} in `{pfun.name}` is not sized: {repr rPt.ty}"
      let bufId := s.nextPromotedGlobalId
      let bufName : GlobalName := ⟨mkName bufId⟩
      let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
      let s' := { s with
        nextPromotedGlobalId := bufId + 1
        promotedGlobals := (bufName, bufGlobal) :: s.promotedGlobals
      }
      pure (ForInStep.yield (s', (targetLoc, bufName, rPt.ty) :: acc))) = .ok (withWlHead hd st1, subs) := by
  refine list_forIn_worklist_step pfun.promotedLocals _ hd
    (fun (targetLoc, ptPolyId) _ s b stp hstp => by
      dsimp only at hstp ⊢
      obtain ⟨rPt, hrPt, hstp⟩ := except_bind_ok hstp
      rw [hrPt]; simp only [bind, Except.bind, pure, Except.pure] at hstp ⊢
      cases hlay : rPt.ty.layout? T
      · rw [hlay] at hstp; simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp
      · rw [hlay] at hstp; try dsimp only at hstp ⊢
        rename_i lay
        cases lay with
        | Sized sz al =>
          cases hstp
          exact ⟨⟨fun _ h => h, fun _ h => Or.inl h⟩, rfl⟩
        | _ => simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hstp; cases hstp)
    st0 st1 [] subs hprom

private theorem ite_error_bind_wl {α : Type} {W : Prop} {P Q : Prop} [Decidable P] [Decidable Q]
    {err : Except String Unit} {k1 k2 : Except String α} {r1 r2 : α}
    (h : (if P then (if Q then (err >>= fun _ => k1) else k1) else k1) = .ok r1)
    (hk : k1 = .ok r1 → W ∧ k2 = .ok r2) :
    W ∧ (if P then (if Q then (err >>= fun _ => k2) else k2) else k2) = .ok r2 := by
  by_cases hp : P
  · by_cases hq : Q
    · simp only [hp, hq, ↓reduceIte] at h ⊢
      obtain ⟨u, hu, hk1⟩ := except_bind_ok h
      have hres := hk hk1
      refine ⟨hres.1, ?_⟩
      change (err >>= fun _ => k2) = .ok r2
      rw [hu]; exact hres.2
    · simp only [hp, hq, ↓reduceIte] at h ⊢; exact hk h
  · simp only [hp, ↓reduceIte] at h ⊢; exact hk h

private theorem instantiatePolyFunction?_normal_no_cg_no_nr_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (hsp : pfun.specialOp? = none)
    (hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit) = false)
    (hne : (pfun.constInitKind != ConstInitKind.None) = false)
    (hcg : (!key.cyclicGids.isEmpty) = false)
    (hnr : (!key.cyclicNoRetagArgs.isEmpty) = false)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiatePolyFunction? T bundle pfun key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
  refine ite_error_bind_wl h fun h => ?_
  rw [hsp] at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
  have hlocW := prove_poly_locals_wl pfun, hd, hloc
  first | rw [hlocW.2] | erw [hlocW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
  rw [hconst, ite_false_eq_true, hne, ite_false_eq_true] at h ⊢
  rw [hcg, ite_false_eq_true] at h ⊢
  try rw [except_pure_bind_eq] at h ⊢
  try rw [except_ok_bind_eq] at h ⊢
  try rw [bind_except_ok_eq] at h ⊢
  rw [Bool.false_or, hnr, ite_false_eq_true] at h ⊢
  close_poly_fn_blk_wl T, bundle, pfun, localsMap, key, stMid, ([] : List (Nat × GlobalName × Ty)),
    (key.inStaticInit || false),
    ({} : Std.HashSet Nat), key.cyclicGids, localTrees, hd, h

private theorem instantiatePolyFunction?_normal_no_cg_nr_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (hsp : pfun.specialOp? = none)
    (hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit) = false)
    (hne : (pfun.constInitKind != ConstInitKind.None) = false)
    (hcg : (!key.cyclicGids.isEmpty) = false)
    (hnr : (!key.cyclicNoRetagArgs.isEmpty) = true)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiatePolyFunction? T bundle pfun key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
  refine ite_error_bind_wl h fun h => ?_
  rw [hsp] at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
  have hlocW := prove_poly_locals_wl pfun, hd, hloc
  first | rw [hlocW.2] | erw [hlocW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
  rw [hconst, ite_false_eq_true, hne, ite_false_eq_true] at h ⊢
  rw [hcg, ite_false_eq_true] at h ⊢
  try rw [except_pure_bind_eq] at h ⊢
  try rw [except_ok_bind_eq] at h ⊢
  try rw [bind_except_ok_eq] at h ⊢
  rw [Bool.false_or, hnr, ite_true_eq_true] at h ⊢
  close_nr_true_wl T, bundle, pfun, localsMap, key, stMid, ([] : List (Nat × GlobalName × Ty)),
    (key.inStaticInit || false), localTrees, hd, h

private theorem instantiatePolyFunction?_normal_cg_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (hsp : pfun.specialOp? = none)
    (hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit) = false)
    (hne : (pfun.constInitKind != ConstInitKind.None) = false)
    (hcg : (!key.cyclicGids.isEmpty) = true)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiatePolyFunction? T bundle pfun key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
  refine ite_error_bind_wl h fun h => ?_
  rw [hsp] at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
  have hlocW := prove_poly_locals_wl pfun, hd, hloc
  first | rw [hlocW.2] | erw [hlocW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
  rw [hconst, ite_false_eq_true, hne, ite_false_eq_true] at h ⊢
  rw [hcg, ite_true_eq_true] at h ⊢
  obtain ⟨cyclicGraph?, hcgOk, h'⟩ := except_bind_ok h
  rw [hcgOk]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  rw [Bool.true_or, ite_true_eq_true] at h' ⊢
  close_nr_true_wl T, bundle, pfun, localsMap, key, stMid, ([] : List (Nat × GlobalName × Ty)),
    (key.inStaticInit || false), localTrees, hd, h'

private theorem instantiatePolyFunction?_promoted_no_cg_no_nr_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (hsp : pfun.specialOp? = none)
    (hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit) = false)
    (hne : (pfun.constInitKind != ConstInitKind.None) = true)
    (hcg : (!key.cyclicGids.isEmpty) = false)
    (hnr : (!key.cyclicNoRetagArgs.isEmpty) = false)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiatePolyFunction? T bundle pfun key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
  refine ite_error_bind_wl h fun h => ?_
  rw [hsp] at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
  have hlocW := prove_poly_locals_wl pfun, hd, hloc
  first | rw [hlocW.2] | erw [hlocW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
  rw [hconst, ite_false_eq_true, hne, ite_true_eq_true] at h ⊢
  obtain ⟨⟨cur1, promotedSubs⟩, hprom, h⟩ := except_bind_ok h
  have hpromW := poly_promoted_locals_wl T bundle pfun key.env stMid cur1 promotedSubs hd hprom
  first | rw [hpromW.2] | erw [hpromW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hpromW.1) id ?_
  rw [hcg, ite_false_eq_true] at h ⊢
  try rw [except_pure_bind_eq] at h ⊢
  try rw [except_ok_bind_eq] at h ⊢
  try rw [bind_except_ok_eq] at h ⊢
  rw [Bool.false_or, hnr, ite_false_eq_true] at h ⊢
  close_poly_fn_blk_wl T, bundle, pfun, localsMap, key, cur1, promotedSubs,
    (key.inStaticInit || true),
    ({} : Std.HashSet Nat), key.cyclicGids, localTrees, hd, h

private theorem instantiatePolyFunction?_promoted_no_cg_nr_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (hsp : pfun.specialOp? = none)
    (hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit) = false)
    (hne : (pfun.constInitKind != ConstInitKind.None) = true)
    (hcg : (!key.cyclicGids.isEmpty) = false)
    (hnr : (!key.cyclicNoRetagArgs.isEmpty) = true)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiatePolyFunction? T bundle pfun key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
  refine ite_error_bind_wl h fun h => ?_
  rw [hsp] at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
  have hlocW := prove_poly_locals_wl pfun, hd, hloc
  first | rw [hlocW.2] | erw [hlocW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
  rw [hconst, ite_false_eq_true, hne, ite_true_eq_true] at h ⊢
  obtain ⟨⟨cur1, promotedSubs⟩, hprom, h⟩ := except_bind_ok h
  have hpromW := poly_promoted_locals_wl T bundle pfun key.env stMid cur1 promotedSubs hd hprom
  first | rw [hpromW.2] | erw [hpromW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hpromW.1) id ?_
  rw [hcg, ite_false_eq_true] at h ⊢
  try rw [except_pure_bind_eq] at h ⊢
  try rw [except_ok_bind_eq] at h ⊢
  try rw [bind_except_ok_eq] at h ⊢
  rw [Bool.false_or, hnr, ite_true_eq_true] at h ⊢
  close_nr_true_wl T, bundle, pfun, localsMap, key, cur1, promotedSubs,
    (key.inStaticInit || true), localTrees, hd, h

private theorem instantiatePolyFunction?_promoted_cg_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (hsp : pfun.specialOp? = none)
    (hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit) = false)
    (hne : (pfun.constInitKind != ConstInitKind.None) = true)
    (hcg : (!key.cyclicGids.isEmpty) = true)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiatePolyFunction? T bundle pfun key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
  refine ite_error_bind_wl h fun h => ?_
  rw [hsp] at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
  have hlocW := prove_poly_locals_wl pfun, hd, hloc
  first | rw [hlocW.2] | erw [hlocW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
  rw [hconst, ite_false_eq_true, hne, ite_true_eq_true] at h ⊢
  obtain ⟨⟨cur1, promotedSubs⟩, hprom, h⟩ := except_bind_ok h
  have hpromW := poly_promoted_locals_wl T bundle pfun key.env stMid cur1 promotedSubs hd hprom
  first | rw [hpromW.2] | erw [hpromW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hpromW.1) id ?_
  rw [hcg, ite_true_eq_true] at h ⊢
  obtain ⟨cyclicGraph?, hcgOk, h'⟩ := except_bind_ok h
  rw [hcgOk]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  rw [Bool.true_or, ite_true_eq_true] at h' ⊢
  close_nr_true_wl T, bundle, pfun, localsMap, key, cur1, promotedSubs,
    (key.inStaticInit || true), localTrees, hd, h'

private theorem static_init_entries_loop_wl
    (entryFn : Nat → MonoState → List Nat → Except String (StaticInitEntry × MonoState))
    (gids : List (Nat × Nat)) (unwrittenFn : Nat × Nat → List Nat)
    (s0 s1 : MonoState) (es0 es1 : List StaticInitEntry) (hd : MonoKey × FnName)
    (hFor : ForIn.forIn gids (s0, es0) (fun (x : Nat × Nat) __s => do
      let (e, curSt') ← entryFn x.1 __s.1 (unwrittenFn x)
      return ForInStep.yield (curSt', __s.2 ++ [e])) = .ok (s1, es1))
    (hEntryWl : ∀ sgid s0 unw e s1, entryFn sgid s0 unw = .ok (e, s1) →
      WorklistStepInv s0 s1 ∧ entryFn sgid (withWlHead hd s0) unw = .ok (e, withWlHead hd s1)) :
    WorklistStepInv s0 s1 ∧
    ForIn.forIn gids (withWlHead hd s0, es0) (fun (x : Nat × Nat) __s => do
      let (e, curSt') ← entryFn x.1 __s.1 (unwrittenFn x)
      return ForInStep.yield (curSt', __s.2 ++ [e])) = .ok (withWlHead hd s1, es1) := by
  refine list_forIn_worklist_step gids _ hd (fun x _ s b stp hstp => ?_) s0 s1 es0 es1 hFor
  dsimp only at hstp ⊢
  obtain ⟨⟨e, curSt'⟩, hEntry, hs⟩ := except_bind_ok hstp
  have hs' := except_pure_ok_eq hs; cases hs'
  exact except_bind_step_wl (s1 := curSt') (e, withWlHead hd curSt')
    (hEntryWl x.1 s (unwrittenFn x) e curSt' hEntry)
    (WorklistStepInv.refl curSt') rfl

private theorem static_init_two_loops_wl
    (entryFn : Nat → MonoState → List Nat → Except String (StaticInitEntry × MonoState))
    (gids1 gids2 : List (Nat × Nat))
    (unw1 unw2 : Nat × Nat → List Nat)
    (s0 s1 s2 : MonoState) (es1 es2 : List StaticInitEntry) (hd : MonoKey × FnName)
    (hFor1 : ForIn.forIn gids1 (s0, []) (fun (x : Nat × Nat) __s => do
      let (e, curSt') ← entryFn x.1 __s.1 (unw1 x)
      return ForInStep.yield (curSt', __s.2 ++ [e])) = .ok (s1, es1))
    (hFor2 : ForIn.forIn gids2 (s1, []) (fun (x : Nat × Nat) __s => do
      let (e, curSt') ← entryFn x.1 __s.1 (unw2 x)
      return ForInStep.yield (curSt', __s.2 ++ [e])) = .ok (s2, es2))
    (hEntryWl : ∀ sgid s0 unw e s1, entryFn sgid s0 unw = .ok (e, s1) →
      WorklistStepInv s0 s1 ∧ entryFn sgid (withWlHead hd s0) unw = .ok (e, withWlHead hd s1)) :
    (WorklistStepInv s0 s1 ∧
      ForIn.forIn gids1 (withWlHead hd s0, []) (fun (x : Nat × Nat) __s => do
        let (e, curSt') ← entryFn x.1 __s.1 (unw1 x)
        return ForInStep.yield (curSt', __s.2 ++ [e])) = .ok (withWlHead hd s1, es1)) ∧
    (WorklistStepInv s1 s2 ∧
      ForIn.forIn gids2 (withWlHead hd s1, []) (fun (x : Nat × Nat) __s => do
        let (e, curSt') ← entryFn x.1 __s.1 (unw2 x)
        return ForInStep.yield (curSt', __s.2 ++ [e])) = .ok (withWlHead hd s2, es2)) :=
  ⟨static_init_entries_loop_wl entryFn gids1 unw1 s0 s1 [] es1 hd hFor1 hEntryWl,
   static_init_entries_loop_wl entryFn gids2 unw2 s1 s2 [] es2 hd hFor2 hEntryWl⟩

private theorem instantiatePolyFunction?_constInit_wl (T : Type) [Target T]
    (bundle : PolyBundle) (pfun : PolyFunction) (key : MonoKey)
    (hsp : pfun.specialOp? = none)
    (hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit) = true)
    (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiatePolyFunction? T bundle pfun key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
  refine ite_error_bind_wl h fun h => ?_
  rw [hsp] at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
  have hlocW := prove_poly_locals_wl pfun, hd, hloc
  first | rw [hlocW.2] | erw [hlocW.2]
  first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
  refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
  rw [hconst, ite_true_eq_true] at h ⊢
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none => rw [hret] at h; cases h
  | some retTy =>
    rw [hret] at h; dsimp only at h ⊢
    obtain ⟨⟨retBufName, flagName, lockName, cur1⟩, hec, h⟩ := except_bind_ok h
    have hecW := ensureConstInitCache?_worklist_step T pfun key retTy stMid cur1 retBufName flagName lockName hd hec
    rw [hecW.2]; dsimp only [bind, Except.bind] at h ⊢
    obtain ⟨graph, hgr, h⟩ := except_bind_ok h
    rw [hgr]; dsimp only [bind, Except.bind] at h ⊢
    obtain ⟨orderedAll, hord, h⟩ := except_bind_ok h
    rw [hord]; dsimp only [bind, Except.bind] at h ⊢
    obtain ⟨resPre, hforPre, h⟩ := except_bind_ok h
    obtain ⟨resPost, hforPost, h⟩ := except_bind_ok h
    have hTwo := static_init_two_loops_wl _ _ _ _ _ cur1 resPre.1 resPost.1 resPre.2 resPost.2 hd hforPre hforPost
      (fun sgid s0 unw e s1 hEntry => by
        revert hEntry; close_static_init_entry_wl T, bundle, sgid, s0, hd)
    have hPreW := hTwo.1
    have hPostW := hTwo.2
    first | rw [hPreW.2] | erw [hPreW.2]
    dsimp only [bind, Except.bind] at h ⊢
    first | rw [hPostW.2] | erw [hPostW.2]
    dsimp only [bind, Except.bind] at h ⊢
    refine And.imp (fun hw => WorklistStepInv.trans hecW.1 (WorklistStepInv.trans hPreW.1 (WorklistStepInv.trans hPostW.1 hw))) id ?_
    have h' := except_pure_ok_eq h
    have hfn := congrArg Prod.fst h'
    have hst := congrArg Prod.snd h'
    dsimp only at hfn hst
    subst hfn; subst hst
    refine ⟨(internInst_worklist_step resPost.1 _ hd).1, ?_⟩
    rw [(internInst_worklist_step resPost.1 _ hd).2]
    rfl

theorem instantiateFunction?_worklist_step (T : Type) [Target T] (bundle : PolyBundle)
    (key : MonoKey) (st st' : MonoState) (fn : Function) (hd : MonoKey × FnName)
    (h : instantiateFunction? T bundle key st = .ok (fn, st')) :
    WorklistStepInv st st' ∧
    instantiateFunction? T bundle key (withWlHead hd st) = .ok (fn, withWlHead hd st') := by
  unfold instantiateFunction? at h ⊢
  obtain ⟨pfun, hpf, h⟩ := except_bind_ok h
  rw [hpf]; simp only [bind, Except.bind] at h ⊢
  cases hsp : pfun.specialOp? with
  | some sop =>
    unfold instantiatePolyFunction? at h ⊢; dsimp only at h ⊢
    refine ite_error_bind_wl h fun h => ?_
    rw [hsp] at h ⊢; dsimp only at h ⊢
    obtain ⟨_, hchk, h⟩ := except_bind_ok h
    apply except_bind_wl_congr hchk
    obtain ⟨⟨localsMap, localTrees, stMid⟩, hloc, h⟩ := except_bind_ok h
    have hlocW := prove_poly_locals_wl pfun, hd, hloc
    first | rw [hlocW.2] | erw [hlocW.2]
    first | rw [except_ok_bind_eq] | rw [bind_except_ok_eq]
    refine And.imp (WorklistStepInv.trans hlocW.1) id ?_
    exact instantiateSpecialOp?_worklist_step T bundle pfun key localsMap sop stMid st' fn hd h
  | none =>
    cases hconst : (pfun.constInitKind == ConstInitKind.ConstOrPromoted && !key.inStaticInit)
    · cases hne : (pfun.constInitKind != ConstInitKind.None)
      · cases hcg : !key.cyclicGids.isEmpty
        · cases hnr : !key.cyclicNoRetagArgs.isEmpty
          · exact instantiatePolyFunction?_normal_no_cg_no_nr_wl T bundle pfun key hsp hconst hne hcg hnr st st' fn hd h
          · exact instantiatePolyFunction?_normal_no_cg_nr_wl T bundle pfun key hsp hconst hne hcg hnr st st' fn hd h
        · exact instantiatePolyFunction?_normal_cg_wl T bundle pfun key hsp hconst hne hcg st st' fn hd h
      · cases hcg : !key.cyclicGids.isEmpty
        · cases hnr : !key.cyclicNoRetagArgs.isEmpty
          · exact instantiatePolyFunction?_promoted_no_cg_no_nr_wl T bundle pfun key hsp hconst hne hcg hnr st st' fn hd h
          · exact instantiatePolyFunction?_promoted_no_cg_nr_wl T bundle pfun key hsp hconst hne hcg hnr st st' fn hd h
        · exact instantiatePolyFunction?_promoted_cg_wl T bundle pfun key hsp hconst hne hcg st st' fn hd h
    · exact instantiatePolyFunction?_constInit_wl T bundle pfun key hsp hconst st st' fn hd h

end WorklistStepSection

end LLBC.Poly
