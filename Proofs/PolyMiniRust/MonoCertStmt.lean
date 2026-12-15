import PolyMiniRust.MonoSpec
import Tools.Monomorphize
import Proofs.PolyMiniRust.MonoCertBeq
import Proofs.PolyMiniRust.MonoCertExpr

/-!
# Kernel-Checked Monomorphization Certificate Verifier: Statements, Terminators & Blocks

Sections 5 of `MonoCert`: `checkArgInst`, `checkStmtInst`, `checkStmtListInst`,
`checkTermInst`, `checkBlockInst`, and their soundness theorems.
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Section 5: `ArgInst`, `StmtInst`, `StmtListInst`, `TermInst`, and `BlockInst` -/

def checkArgInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId)) :
    PolyArgumentExpr → ArgumentExpr → Bool
  | .ByValue v, .ByValue mv => checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys v mv
  | .InPlace p, .InPlace mp => checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false p mp
  | _, _ => false

theorem checkArgInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (a : PolyArgumentExpr) (ma : ArgumentExpr)
    (h : checkArgInst T bundle prog tbl cert env promotedSubs localPolyTys a ma = true) :
    ArgInst T bundle prog tbl env promotedSubs localPolyTys a ma := by
  cases a <;> cases ma <;> simp [checkArgInst] at h
  · exact .byValue _ _ (checkValueInst_sound T bundle prog tbl cert env promotedSubs localPolyTys _ _ h)
  · exact .inPlace _ _ (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false _ _ h)

def checkArgListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId)) :
    List PolyArgumentExpr → List ArgumentExpr → Bool
  | [], [] => true
  | a :: as, ma :: mas =>
    checkArgInst T bundle prog tbl cert env promotedSubs localPolyTys a ma &&
    checkArgListInst T bundle prog tbl cert env promotedSubs localPolyTys as mas
  | _, _ => false

theorem checkArgListInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId)) :
    ∀ (args : List PolyArgumentExpr) (mArgs : List ArgumentExpr),
      checkArgListInst T bundle prog tbl cert env promotedSubs localPolyTys args mArgs = true →
      ListRel (ArgInst T bundle prog tbl env promotedSubs localPolyTys) args mArgs
  | [], [], _ => .nil
  | a :: as, ma :: mas, h => by
    simp only [checkArgListInst, Bool.and_eq_true] at h
    exact .cons (checkArgInst_sound T bundle prog tbl cert env promotedSubs localPolyTys a ma h.1)
      (checkArgListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys as mas h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [checkArgListInst] at h

def checkStmtInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId)) :
    PolyStatement → Statement → Bool
  | .Assign dest src, .Assign mDest mSrc =>
    checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest &&
    checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys src mSrc
  | .PlaceMention p, .PlaceMention mP =>
    checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false p mP
  | .SetDiscriminant dest adtId vIdx, .SetDiscriminant mDest disc =>
    checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest &&
    match variantDiscriminant? bundle adtId vIdx with
    | .ok d => disc == d
    | .error _ => false
  | .Validate p fnEntry, .Validate mP mFnEntry =>
    fnEntry == mFnEntry &&
    checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false p mP
  | .Deinit p, .Deinit mP =>
    checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false p mP
  | .StorageLive loc, .StorageLive mLoc => mLoc == ⟨mkName loc⟩
  | .StorageDead loc, .StorageDead mLoc => mLoc == ⟨mkName loc⟩
  | _, _ => false

theorem checkStmtInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (s : PolyStatement) (ms : Statement)
    (h : checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s ms = true) :
    StmtInst T bundle prog tbl env promotedSubs localPolyTys s ms := by
  cases s <;> cases ms <;> simp [checkStmtInst] at h
  · exact .assign _ _ _ _
      (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false _ _ h.1)
      (checkValueInst_sound T bundle prog tbl cert env promotedSubs localPolyTys _ _ h.2)
  · exact .placeMention _ _
      (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false _ _ h)
  · rename_i dest adtId vIdx mDest disc
    cases hvd : variantDiscriminant? bundle adtId vIdx with
    | error _ => simp [hvd] at h
    | ok d =>
      simp only [hvd] at h
      have hd : disc = d := beq_iff_eq.mp h.2
      subst hd
      exact .setDiscriminant dest adtId vIdx mDest disc
        (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest h.1)
        hvd
  · rename_i p fnEntry mP mFnEntry
    have hf : fnEntry = mFnEntry := h.1
    subst hf
    exact .validate p fnEntry mP
      (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false p mP h.2)
  · exact .deinit _ _
      (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false _ _ h)
  · rw [localName_eq_of_beq h]; exact .storageLive _
  · rw [localName_eq_of_beq h]; exact .storageDead _

mutual
  private def collectPlaceDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyPlaceExpr → Option (List PolyPlaceExpr)
    | .Local _ | .Global _ _ _ => some []
    | .Deref operand _ => collectValueDiscPlaces? T bundle env operand
    | .Field root _ | .Downcast root _ _ => collectPlaceDiscPlaces? T bundle env root
    | .Index root index => do
      let ps1 ← collectPlaceDiscPlaces? T bundle env root
      let ps2 ← collectValueDiscPlaces? T bundle env index
      some (ps1 ++ ps2)

  private def collectValueListDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      List PolyValueExpr → Option (List PolyPlaceExpr)
    | [] => some []
    | v :: rest => do
      let ps1 ← collectValueDiscPlaces? T bundle env v
      let ps2 ← collectValueListDiscPlaces? T bundle env rest
      some (ps1 ++ ps2)

  private def collectValueDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyValueExpr → Option (List PolyPlaceExpr)
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => some []
    | .Tuple elems _ => collectValueListDiscPlaces? T bundle env elems
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v =>
      collectValueDiscPlaces? T bundle env v
    | .GetDiscriminant place placeTy? => do
      let inner ← collectPlaceDiscPlaces? T bundle env place
      match placeTy? with
      | some ptId =>
        let mPt ← (resolvePolyTy? T bundle env ptId).toOption
        match mPt with
        | .Enum .. => some inner
        | _ => some (inner ++ [place])
      | none => some inner
    | .Load place | .AddrOf place _ => collectPlaceDiscPlaces? T bundle env place
    | .BinOp _ l r => do
      let ps1 ← collectValueDiscPlaces? T bundle env l
      let ps2 ← collectValueDiscPlaces? T bundle env r
      some (ps1 ++ ps2)
end

private def collectStmtDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyStatement → Option (List PolyPlaceExpr)
  | .Assign dest src => do
    let ps1 ← collectPlaceDiscPlaces? T bundle env dest
    let ps2 ← collectValueDiscPlaces? T bundle env src
    some (ps1 ++ ps2)
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
    collectPlaceDiscPlaces? T bundle env p
  | .StorageLive _ | .StorageDead _ => some []

private def collectArgDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyArgumentExpr → Option (List PolyPlaceExpr)
  | .ByValue v => collectValueDiscPlaces? T bundle env v
  | .InPlace p => collectPlaceDiscPlaces? T bundle env p

private def collectTermDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyTerminator → Option (List PolyPlaceExpr)
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => some []
  | .Switch val _ _ | .StartUnwind val _ => collectValueDiscPlaces? T bundle env val
  | .Intrinsic _ args ret _ => do
    let ps1 ← collectValueListDiscPlaces? T bundle env args
    let ps2 ← collectPlaceDiscPlaces? T bundle env ret
    some (ps1 ++ ps2)
  | .Call callee _ args ret _ _ => do
    match (resolveCalleeFull? T bundle env callee).toOption with
    | some .noopDestruct =>
      let mut ps : List PolyPlaceExpr := []
      if let [.ByValue (.AddrOf p _)] := args then
        ps := ← collectPlaceDiscPlaces? T bundle env p
      -- Note: `ret` disc places are handled if any; for noopDestruct `mPlace` precedes `mP`.
      some ps
    | _ =>
      let mut ps : List PolyPlaceExpr := []
      for a in args do
        ps := ps ++ (← collectArgDiscPlaces? T bundle env a)
      let pr ← collectPlaceDiscPlaces? T bundle env ret
      some (ps ++ pr)
  | .CallIndirect fnVal _ args ret _ _ => do
    let mut ps ← collectValueDiscPlaces? T bundle env fnVal
    for a in args do
      ps := ps ++ (← collectArgDiscPlaces? T bundle env a)
    let pr ← collectPlaceDiscPlaces? T bundle env ret
    some (ps ++ pr)
  | .Drop place _ _ _ _ _ packedSub? _ => do
    match packedSub? with
    | some (base, _, _) => collectPlaceDiscPlaces? T bundle env base
    | none => collectPlaceDiscPlaces? T bundle env place

private def peelMentions (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId)) :
    List PolyPlaceExpr → List Statement → Option (List Statement)
  | [], ms => some ms
  | dp :: dps, (.PlaceMention mDp) :: ms =>
    if checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dp mDp then
      peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms
    else none
  | _, _ => none

private theorem peelMentions_wrap (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (fnLocals : SpecMap LocalName Ty) (ps : List PolyStatement) :
    ∀ (dps : List PolyPlaceExpr) (ms rem : List Statement),
      peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms = some rem →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ps rem →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ps ms
  | [], ms, rem, h, hs => by
    simp [peelMentions] at h; subst h; exact hs
  | dp :: dps, ms, rem, h, hs => by
    cases ms with
    | nil => simp [peelMentions] at h
    | cons m ms' =>
      cases m with
      | PlaceMention mDp =>
        simp only [peelMentions] at h
        cases hc : checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dp mDp
        · simp [hc] at h
        · simp only [hc, ↓reduceIte] at h
          exact .prependMention dp mDp ps ms'
            (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false dp mDp hc)
            (peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ps dps ms' rem h hs)
      | _ => simp [peelMentions] at h

private def checkIntWithOverflowSwap (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (fnLocals : SpecMap LocalName Ty)
    (dest : PolyPlaceExpr) (iop : IntBinOpWithOverflow) (l r : PolyValueExpr)
    (rem0 : List Statement) (tailCheck : List Statement → Bool) : Bool :=
  match rem0 with
  | .StorageLive tmpLoc ::
    .Assign (.Local tmpLoc') (.BinOp (.IntWithOverflow iop') mLeft mRight) ::
    .Assign mDest (.Tuple [.Load (.Field (.Local tmpLoc1) i0), .Load (.Field (.Local tmpLoc0) i1)] destTy) ::
    .StorageDead tmpLoc'' :: rem =>
    i0 == 1 && i1 == 0 &&
    tmpLoc == tmpLoc' && tmpLoc == tmpLoc1 && tmpLoc == tmpLoc0 && tmpLoc == tmpLoc'' &&
    iop == iop' &&
    match destTy with
    | .Tuple [( _o1, .Bool), ( _o2, .Int it)] _hl none =>
      match it.withOverflow? T, fnLocals.get tmpLoc with
      | some woTy, some tmpTy =>
        fastEqTy certEqFuel tmpTy woTy &&
        checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest &&
        checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys l mLeft &&
        checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys r mRight &&
        tailCheck rem
      | _, _ => false
    | _ => false
  | _ => false

private theorem checkIntWithOverflowSwap_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (fnLocals : SpecMap LocalName Ty)
    (dest : PolyPlaceExpr) (iop : IntBinOpWithOverflow) (l r : PolyValueExpr)
    (ss : List PolyStatement) (rem0 : List Statement) (tailCheck : List Statement → Bool)
    (htail : ∀ rem, tailCheck rem = true → StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ss rem)
    (h : checkIntWithOverflowSwap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
          dest iop l r rem0 tailCheck = true) :
    StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals
      (.Assign dest (.BinOp (.IntWithOverflow iop) l r) :: ss) rem0 := by
  unfold checkIntWithOverflowSwap at h
  cases rem0 with
  | nil => simp at h
  | cons m0 r0 =>
    cases m0 <;> try (simp at h; done)
    rename_i tmpLoc
    cases r0 with
    | nil => simp at h
    | cons m1 r1 =>
      cases m1 <;> try (simp at h; done)
      rename_i lhs rhs
      cases lhs <;> try (simp at h; done)
      rename_i tmpLoc'
      cases rhs <;> try (simp at h; done)
      rename_i op' mLeft mRight
      cases op' <;> try (simp at h; done)
      rename_i iop'
      cases r1 with
      | nil => simp at h
      | cons m2 r2 =>
        cases m2 <;> try (simp at h; done)
        rename_i mDest rhs2
        cases rhs2 <;> try (simp at h; done)
        rename_i tupEs destTy
        cases tupEs <;> try (simp at h; done)
        rename_i e0 tupR0
        cases tupR0 <;> try (simp at h; done)
        rename_i e1 tupR1
        cases tupR1 <;> try (simp at h; done)
        cases e0 <;> try (simp at h; done)
        rename_i p0
        cases p0 <;> try (simp at h; done)
        rename_i f0 i0
        cases f0 <;> try (simp at h; done)
        rename_i tmpLoc1
        cases e1 <;> try (simp at h; done)
        rename_i p1
        cases p1 <;> try (simp at h; done)
        rename_i f1 i1
        cases f1 <;> try (simp at h; done)
        rename_i tmpLoc0
        cases r2 with
        | nil => simp at h
        | cons m3 rem =>
          cases m3 <;> try (simp at h; done)
          rename_i tmpLoc''
          simp only [Bool.and_eq_true] at h
          rcases h with ⟨⟨⟨⟨⟨⟨⟨hi0, hi1⟩, ht1⟩, ht2⟩, ht3⟩, ht4⟩, hiop⟩, hmatch⟩
          have hi0' : i0 = 1 := beq_iff_eq.mp hi0
          have hi1' : i1 = 0 := beq_iff_eq.mp hi1
          have ht1' := localName_eq_of_beq ht1
          have ht2' := localName_eq_of_beq ht2
          have ht3' := localName_eq_of_beq ht3
          have ht4' := localName_eq_of_beq ht4
          have hiop' := intBinOpWithOverflow_eq_of_beq hiop
          subst hi0'; subst hi1'; subst ht1'; subst ht2'; subst ht3'; subst ht4'; subst hiop'
          cases destTy with
          | Tuple fs headLayout uf =>
            cases fs with
            | nil => simp at hmatch
            | cons pf0 pfr0 =>
              cases pfr0 with
              | nil => simp at hmatch
              | cons pf1 pfr1 =>
                cases pfr1 with
                | cons _ _ => simp at hmatch
                | nil =>
                  rcases pf0 with ⟨o1, t1⟩; rcases pf1 with ⟨o2, t2⟩
                  cases t1 <;> cases t2 <;> cases uf <;> try (simp at hmatch; done)
                  rename_i it
                  simp only [] at hmatch
                  cases hwo : it.withOverflow? T with
                  | none => simp [hwo] at hmatch
                  | some woTy =>
                    cases hloc : fnLocals.get tmpLoc with
                    | none => simp [hwo, hloc] at hmatch
                    | some tmpTy =>
                      simp only [hwo, hloc, Bool.and_eq_true] at hmatch
                      rcases hmatch with ⟨⟨⟨⟨htmp, hdest⟩, hl⟩, hr⟩, hrest⟩
                      rw [fastEqTy_eq certEqFuel htmp] at hloc
                      exact .assignIntWithOverflowSwap dest iop l r mDest mLeft mRight
                        (.Tuple [(o1, .Bool), (o2, .Int it)] headLayout none) woTy it tmpLoc ss rem
                        (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest hdest)
                        (checkValueInst_sound T bundle prog tbl cert env promotedSubs localPolyTys l mLeft hl)
                        (checkValueInst_sound T bundle prog tbl cert env promotedSubs localPolyTys r mRight hr)
                        rfl hwo hloc (htail rem hrest)
          | _ => simp at hmatch

def checkStmtListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (fnLocals : SpecMap LocalName Ty) :
    List PolyStatement → List Statement → Bool
  | [], [] => true
  | [], _ :: _ => false
  | s :: ss, ms =>
    match s with
    | .StorageLive loc =>
      if promotedSubs.any (·.1 == loc) then
        checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss ms
      else
        match collectStmtDiscPlaces? T bundle env s with
        | none => false
        | some dps =>
          match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
          | some (m :: rem) =>
            checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
            checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
          | _ => false
    | .StorageDead loc =>
      if promotedSubs.any (·.1 == loc) then
        checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss ms
      else
        match collectStmtDiscPlaces? T bundle env s with
        | none => false
        | some dps =>
          match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
          | some (m :: rem) =>
            checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
            checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
          | _ => false
    | .Validate (.Local lid) false =>
      match fnLocals.get ⟨mkName lid⟩ with
      | some lty =>
        if !tyNeedsValidate lty then
          checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss ms
        else
          match collectStmtDiscPlaces? T bundle env s with
          | none => false
          | some dps =>
            match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
            | some (m :: rem) =>
              checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
              checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
            | _ => false
      | none =>
        match collectStmtDiscPlaces? T bundle env s with
        | none => false
        | some dps =>
          match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
          | some (m :: rem) =>
            checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
            checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
          | _ => false
    | .Assign dest (.BinOp (.IntWithOverflow iop) l r) =>
      match collectStmtDiscPlaces? T bundle env s with
      | none => false
      | some dps =>
        match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
        | some rem0 =>
          if checkIntWithOverflowSwap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
              dest iop l r rem0 (checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss)
          then true
          else
            match rem0 with
            | m :: rem =>
              checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
              checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
            | [] => false
        | none => false
    | .Assign dest (.GetDiscriminant place (some ptId)) =>
      match collectStmtDiscPlaces? T bundle env s with
      | none => false
      | some dps =>
        match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
        | some (m :: rem) =>
          let normalOk :=
            checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
            checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
          if normalOk then true
          else
            match resolvePolyTy? T bundle env ptId, m with
            | .ok (.Enum _ enumDiscTy _ _ _),
              .Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)) =>
              (destIt != enumDiscTy) &&
              checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest &&
              checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false place mPlace &&
              checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
            | .ok mPt, .Assign mDest (.Tuple [] mUnitTy) =>
              (match mPt with | .Enum .. => false | _ => true) &&
              fastEqTy certEqFuel mUnitTy unitTy &&
              checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest &&
              checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
            | .ok mPt, .Assign mDest (.Constant (.Int 0) (.Int _)) =>
              (match mPt with | .Enum .. => false | _ => true) &&
              checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest &&
              checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
            | _, _ => false
        | _ => false
    | _ =>
      match collectStmtDiscPlaces? T bundle env s with
      | none => false
      | some dps =>
        match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
        | some (m :: rem) =>
          checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
          checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
        | _ => false

theorem checkStmtListInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (fnLocals : SpecMap LocalName Ty) :
    ∀ (ps : List PolyStatement) (ms : List Statement),
      checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ps ms = true →
      StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals ps ms := by
  intro ps
  induction ps with
  | nil =>
    intro ms h
    cases ms with
    | nil => exact .nil
    | cons _ _ => simp [checkStmtListInst] at h
  | cons s ss ih =>
    intro ms h
    have handleStandard :
        (match collectStmtDiscPlaces? T bundle env s with
        | none => false
        | some dps =>
          match peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
          | some (m :: rem) =>
            checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys s m &&
            checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem
          | _ => false) = true →
        StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals (s :: ss) ms := by
      intro hs
      cases hd : collectStmtDiscPlaces? T bundle env s with
      | none => simp [hd] at hs
      | some dps =>
        simp only [hd] at hs
        cases hp : peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
        | none => simp [hp] at hs
        | some rem0 =>
          cases rem0 with
          | nil => simp [hp] at hs
          | cons m rem =>
            simp only [hp, Bool.and_eq_true] at hs
            have hcons : StmtListInst T bundle prog tbl env promotedSubs localPolyTys fnLocals (s :: ss) (m :: rem) :=
              .cons s ss m rem
                (checkStmtInst_sound T bundle prog tbl cert env promotedSubs localPolyTys s m hs.1)
                (ih rem hs.2)
            exact peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals (s :: ss) dps ms (m :: rem) hp hcons
    cases s with
    | StorageLive loc =>
      simp only [checkStmtListInst] at h
      split at h
      · rename_i hprom
        exact .skipPromotedLive loc ss ms hprom (ih ms h)
      · exact handleStandard h
    | StorageDead loc =>
      simp only [checkStmtListInst] at h
      split at h
      · rename_i hprom
        exact .skipPromotedDead loc ss ms hprom (ih ms h)
      · exact handleStandard h
    | Validate p fnEntry =>
      cases p <;> cases fnEntry
      · -- .Validate (.Local lid) false
        rename_i lid
        simp only [checkStmtListInst] at h
        cases hget : fnLocals.get ⟨mkName lid⟩ with
        | none => simp [hget] at h; exact handleStandard h
        | some lty =>
          simp only [hget] at h
          split at h
          · rename_i hnv
            exact .skipNoSafePtrValidate lid lty ss ms hget hnv (ih ms h)
          · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
      · exact handleStandard h
    | Assign dest src =>
      cases src with
      | BinOp op l r =>
        cases op with
        | IntWithOverflow iop =>
                simp only [checkStmtListInst] at h
                cases hd : collectStmtDiscPlaces? T bundle env (.Assign dest (.BinOp (.IntWithOverflow iop) l r)) with
                | none => simp [hd] at h
                | some dps =>
                  simp only [hd] at h
                  cases hp : peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
                  | none => simp [hp] at h
                  | some rem0 =>
                    simp only [hp] at h
                    by_cases hsw : checkIntWithOverflowSwap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                        dest iop l r rem0 (checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss) = true
                    · exact peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                        (.Assign dest (.BinOp (.IntWithOverflow iop) l r) :: ss) dps ms rem0 hp
                        (checkIntWithOverflowSwap_sound T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                          dest iop l r ss rem0 _ (fun rem hrem => ih rem hrem) hsw)
                    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h
                      cases rem0 with
                      | nil => simp at h
                      | cons m0 rest0 =>
                        simp only [Bool.and_eq_true] at h
                        exact peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                          (.Assign dest (.BinOp (.IntWithOverflow iop) l r) :: ss) dps ms (m0 :: rest0) hp
                          (.cons _ ss m0 rest0
                            (checkStmtInst_sound T bundle prog tbl cert env promotedSubs localPolyTys _ m0 h.1)
                            (ih rest0 h.2))
        | _ => exact handleStandard h
      | GetDiscriminant place ptOpt =>
        cases ptOpt with
        | none => exact handleStandard h
        | some ptId =>
          simp only [checkStmtListInst] at h
          cases hd : collectStmtDiscPlaces? T bundle env (.Assign dest (.GetDiscriminant place (some ptId))) with
          | none => simp [hd] at h
          | some dps =>
            simp only [hd] at h
            cases hp : peelMentions T bundle prog tbl cert env promotedSubs localPolyTys dps ms with
            | none => simp [hp] at h
            | some rem0 =>
              cases rem0 with
              | nil => simp [hp] at h
              | cons m rem =>
                simp only [hp] at h
                by_cases hnorm : (checkStmtInst T bundle prog tbl cert env promotedSubs localPolyTys
                    (.Assign dest (.GetDiscriminant place (some ptId))) m &&
                    checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals ss rem) = true
                · simp only [Bool.and_eq_true] at hnorm
                  exact peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                    _ dps ms (m :: rem) hp
                    (.cons _ ss m rem
                      (checkStmtInst_sound T bundle prog tbl cert env promotedSubs localPolyTys _ m hnorm.1)
                      (ih rem hnorm.2))
                · simp only [hnorm, Bool.false_eq_true, ↓reduceIte] at h
                  cases hres : resolvePolyTy? T bundle env ptId with
                  | error _ => simp [hres] at h
                  | ok mPt =>
                    cases m with
                    | Assign mDest mSrc =>
                      cases mSrc with
                      | UnOp op arg =>
                        cases op with
                        | Cast cop =>
                          cases cop with
                          | IntToInt destIt =>
                            cases arg with
                            | GetDiscriminant mPlace =>
                              cases mPt with
                              | Enum variants enumDiscTy d sz al =>
                                simp only [hres, Bool.and_eq_true] at h
                                rcases h with ⟨⟨⟨hne, hdest⟩, hpl⟩, hrest⟩
                                have hne' : destIt ≠ enumDiscTy := by
                                  intro heq; subst heq; simp [bne] at hne
                                exact peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                                  _ dps ms _ hp
                                  (.assignDiscrCast dest place ptId mDest mPlace variants enumDiscTy destIt d sz al ss rem
                                    hres hne'
                                    (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest hdest)
                                    (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false place mPlace hpl)
                                    (ih rem hrest))
                              | _ => simp [hres] at h
                            | _ =>
                              cases mPt <;> simp [hres] at h
                          | _ =>
                            cases mPt <;> simp [hres] at h
                        | _ =>
                          cases mPt <;> simp [hres] at h
                      | Tuple es mUnitTy =>
                        cases es with
                        | cons _ _ => cases mPt <;> simp [hres] at h
                        | nil =>
                          cases mPt with
                          | Enum _ _ _ _ _ => simp [hres] at h
                          | _ =>
                            simp only [hres, Bool.and_eq_true] at h
                            have hu := fastEqTy_eq certEqFuel h.1.1.2
                            subst hu
                            exact peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                              _ dps ms _ hp
                              (.assignDiscrNonEnumUnit dest place ptId _ mDest ss rem hres
                                (fun _ _ _ _ _ heq => nomatch heq)
                                (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest h.1.2)
                                (ih rem h.2))
                      | Constant c ty =>
                        cases c <;> cases ty <;> try (cases mPt <;> simp [hres] at h; done)
                        rename_i val destIt
                        by_cases hval0 : val = 0
                        · subst hval0
                          cases mPt with
                          | Enum _ _ _ _ _ => simp [hres] at h
                          | _ =>
                            simp only [hres, Bool.and_eq_true] at h
                            exact peelMentions_wrap T bundle prog tbl cert env promotedSubs localPolyTys fnLocals
                              _ dps ms _ hp
                              (.assignDiscrNonEnumInt dest place ptId _ mDest destIt ss rem hres
                                (fun _ _ _ _ _ heq => nomatch heq)
                                (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false dest mDest h.1.2)
                                (ih rem h.2))
                        · cases val with
                          | ofNat n =>
                            cases n with
                            | zero => exact absurd rfl hval0
                            | succ _ => cases mPt <;> (simp only [hres] at h; cases h)
                          | negSucc _ => cases mPt <;> (simp only [hres] at h; cases h)
                      | _ => cases mPt <;> simp [hres] at h
                    | _ => cases mPt <;> simp [hres] at h
      | _ => exact handleStandard h
    | PlaceMention _ | SetDiscriminant _ _ _ | Deinit _ => exact handleStandard h

def checkTermInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (inStaticInit : Bool) (blkKind : BbKind)
    (fnBlocks : SpecMap BbName BasicBlock) (fnLocals : SpecMap LocalName Ty)
    (pterm : PolyTerminator) (termStmts : List Statement) (mterm : Terminator) : Bool :=
  match pterm with
  | .Goto bid =>
    termStmts.isEmpty &&
    match mterm with | .Goto mbid => mbid == ⟨mkName bid⟩ | _ => false
  | .Switch val cases fb =>
    termStmts.isEmpty &&
    match mterm with
    | .Switch mVal cmap mFb =>
      checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys val mVal &&
      fastEqSpecMap (· == ·) (· == ·) cmap
        (cases.foldl (fun m (k, bid) => (m.insert k ⟨mkName bid⟩).2) SpecMap.empty) &&
      mFb == ⟨mkName fb⟩
    | _ => false
  | .Unreachable =>
    termStmts.isEmpty && match mterm with | .Unreachable => true | _ => false
  | .Intrinsic intr args ret nextOpt =>
    termStmts.isEmpty &&
    match mterm with
    | .Intrinsic mIntr mArgs mRet mNextOpt =>
      mIntr == intr.toMini &&
      checkValueListInst T bundle prog tbl cert env promotedSubs localPolyTys args mArgs &&
      checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet &&
      fastEqOption (· == ·) mNextOpt (nextOpt.map (fun b => ⟨mkName b⟩))
    | _ => false
  | .Call callee cc args ret nextOpt unwindOpt =>
    match resolveCalleeFull? T bundle env callee with
    | .error _ => false
    | .ok .noopDestruct =>
      let (mPlaceStmts, mAssignStmts) : List Statement × List Statement :=
        match termStmts with
        | [s1@(.PlaceMention _), s2@(.Assign _ (.Tuple [] _))] => ([s1], [s2])
        | [s1@(.PlaceMention _)] => ([s1], [])
        | [s2@(.Assign _ (.Tuple [] _))] => ([], [s2])
        | [] => ([], [])
        | _ => ([], [])
      let splitOk :=
        match termStmts with
        | [(.PlaceMention _), (.Assign _ (.Tuple [] _))]
        | [(.PlaceMention _)]
        | [(.Assign _ (.Tuple [] _))]
        | [] => true
        | _ => false
      let placeOk := match mPlaceStmts with
        | [] => true
        | [.PlaceMention mP] =>
          match args with
          | [.ByValue (.AddrOf p _)] =>
            checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys true p mP
          | _ => false
        | _ => false
      let (retOk, mRetOk) := match mAssignStmts with
        | [] =>
          match synthPlace? T bundle tbl cert env promotedSubs false ret with
          | some mRet => (true, checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet)
          | none => (false, false)
        | [.Assign mRet (.Tuple [] mUnitTy)] =>
          (fastEqTy certEqFuel mUnitTy unitTy,
           checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet)
        | _ => (false, false)
      let termOk := fastEqTerminator certEqFuel mterm
        (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
      splitOk && placeOk && retOk && mRetOk && termOk
    | .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?) =>
      termStmts.isEmpty &&
      match mterm with
      | .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) mCc mArgs mRet mNextOpt mUwOpt =>
        mCc == cc &&
        fastEqOption (· == ·) mNextOpt (nextOpt.map (fun b => ⟨mkName b⟩)) &&
        fastEqOption (· == ·) mUwOpt (unwindOpt.map (fun b => ⟨mkName b⟩)) &&
        checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet &&
        match buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
            mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
            dynAssocTraitArgs dynNonSelfArgKey? with
        | .ok (cacheKey, none, trampFn) =>
          (match tbl.dynTrampoline cacheKey with | some nm => nm == fnName | none => false) &&
          (match prog.functions.get fnName with | some fn => fastEqFunction certEqFuel fn trampFn | none => false) &&
          checkArgListInst T bundle prog tbl cert env promotedSubs localPolyTys args mArgs
        | .ok (cacheKey, some rawRecvTy, trampFn) =>
          (match tbl.dynTrampoline cacheKey with | some nm => nm == fnName | none => false) &&
          (match prog.functions.get fnName with | some fn => fastEqFunction certEqFuel fn trampFn | none => false) &&
          match mArgs with
          | .ByValue (.AddrOf recvPlace rawRecvTy') :: rest =>
            rawRecvTy' == rawRecvTy &&
            checkArgListInst T bundle prog tbl cert env promotedSubs localPolyTys args (.InPlace recvPlace :: rest)
          | _ => false
        | .error _ => false
      | _ => false
    | .ok _ =>
      termStmts.isEmpty &&
      match mterm with
      | .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) mCc mArgs mRet mNextOpt mUwOpt =>
        mCc == cc &&
        fastEqOption (· == ·) mNextOpt (nextOpt.map (fun b => ⟨mkName b⟩)) &&
        fastEqOption (· == ·) mUwOpt (unwindOpt.map (fun b => ⟨mkName b⟩)) &&
        checkCalleeInst T bundle prog tbl cert env inStaticInit callee (some fnName) &&
        checkArgListInst T bundle prog tbl cert env promotedSubs localPolyTys args mArgs &&
        checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet
      | _ => false
  | .CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    termStmts.isEmpty &&
    match mterm with
    | .Call mFnVal mCc mArgs mRet mNextOpt mUwOpt =>
      mCc == cc &&
      fastEqOption (· == ·) mNextOpt (nextOpt.map (fun b => ⟨mkName b⟩)) &&
      fastEqOption (· == ·) mUwOpt (unwindOpt.map (fun b => ⟨mkName b⟩)) &&
      checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys fnVal mFnVal &&
      checkArgListInst T bundle prog tbl cert env promotedSubs localPolyTys args mArgs &&
      checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet
    | _ => false
  | .Drop place ty callee nextBlock unwindBlock _packAlign? packedSub? placeDeads =>
    let placeDeadStmts := (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩
    match resolveCalleeFull? T bundle env callee with
    | .error _ => false
    | .ok rc =>
      match dropCalleeNeedsDrop? T bundle env callee rc with
      | .error _ => false
      | .ok false =>
        match termStmts, mterm with
        | .PlaceMention mPlace :: remDeads, .Goto nb =>
          nb == ⟨mkName nextBlock⟩ &&
          fastEqList (fastEqStatement certEqFuel) remDeads placeDeadStmts &&
          checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys true place mPlace
        | _, _ => false
      | .ok true =>
        match mterm with
        | .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
            [.ByValue (.AddrOf mPlace (.Raw mk))] (.Local retLoc) (some afterBb) uwBb? =>
          match termStmts with
          | [.StorageLive retLoc'] =>
            retLoc' == retLoc &&
            checkCalleeInst T bundle prog tbl cert env inStaticInit callee (some fnName) &&
            (match resolveMetaKind? T bundle env ty with
             | .ok mk' => mk == mk'
             | .error _ => false) &&
            checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys true place mPlace &&
            (match fnLocals.get retLoc' with | some rty => fastEqTy certEqFuel rty unitTy | none => false) &&
            let deadStmts := .StorageDead retLoc' :: placeDeadStmts
            (match fnBlocks.get afterBb with
             | some ab => fastEqBasicBlock certEqFuel ab { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind }
             | none => false) &&
            match unwindBlock, uwBb? with
            | none, none => true
            | some u, some uwBb =>
              match fnBlocks.get uwBb with
              | some uwb => fastEqBasicBlock certEqFuel uwb { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwb.kind }
              | none => false
            | _, _ => false
          | .StorageLive tmpLoc :: .Assign (.Local tmpLoc') stageLoadExpr :: _ =>
            match mPlace with
            | .Local tmpLoc'' =>
              tmpLoc == tmpLoc' && tmpLoc == tmpLoc'' &&
              checkCalleeInst T bundle prog tbl cert env inStaticInit callee (some fnName) &&
              match resolvePolyTy? T bundle env ty with
              | .error _ => false
              | .ok mTy =>
                match mTy.layout? T with
                | some (.Sized mSz _) =>
                  let expRawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
                  let valStmts := if tyNeedsValidate mTy then [Statement.Validate (.Local tmpLoc) false] else []
                  let deadStmts := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
                  (.Raw mk : PtrType) == expRawPtrTy &&
                  (match fnLocals.get tmpLoc with | some tty => fastEqTy certEqFuel tty mTy | none => false) &&
                  (match fnLocals.get retLoc with | some rty => fastEqTy certEqFuel rty unitTy | none => false) &&
                  (match fnBlocks.get afterBb with
                   | some ab => fastEqBasicBlock certEqFuel ab { statements := deadStmts, terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind }
                   | none => false) &&
                  (match unwindBlock, uwBb? with
                   | none, none => true
                   | some u, some uwBb =>
                     match fnBlocks.get uwBb with
                     | some uwb => fastEqBasicBlock certEqFuel uwb { statements := deadStmts, terminator := .Goto ⟨mkName u⟩, kind := uwb.kind }
                     | none => false
                   | _, _ => false) &&
                  match packedSub? with
                  | none =>
                    match stageLoadExpr with
                    | .Load mStagePlace =>
                      let deinitStmts := [Statement.Deinit (.Deref (.AddrOf mStagePlace (.Raw .None)) (.Array (.Int u8IntTy) mSz.bytes))]
                      let expectedStmts := [.StorageLive tmpLoc, .Assign (.Local tmpLoc) (.Load mStagePlace)] ++ deinitStmts ++ valStmts ++ [.StorageLive retLoc]
                      checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false place mStagePlace &&
                      fastEqList (fastEqStatement certEqFuel) termStmts expectedStmts
                    | _ => false
                  | some (base, fromIdx, count) =>
                    let mBase? : Option PlaceExpr :=
                      match stageLoadExpr with
                      | .Tuple (.Load (.Index mBase _) :: _) _ => some mBase
                      | _ => synthPlace? T bundle tbl cert env promotedSubs false base
                    match mBase? with
                    | none => false
                    | some mBase =>
                      let usizeTy : Ty := .Int (IntType.usizeTy T)
                      let elemPlaces := (List.range count).map fun i =>
                        PlaceExpr.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy)
                      let expectedLoad := ValueExpr.Tuple (elemPlaces.map ValueExpr.Load) mTy
                      let deinitStmts := match mTy with
                        | .Array elemTy _ =>
                          match elemTy.layout? T with
                          | some (.Sized elemSz _) =>
                            elemPlaces.map fun ep => Statement.Deinit (.Deref (.AddrOf ep (.Raw .None)) (.Array (.Int u8IntTy) elemSz.bytes))
                          | _ => []
                        | _ => []
                      let expectedStmts := [.StorageLive tmpLoc, .Assign (.Local tmpLoc) expectedLoad] ++ deinitStmts ++ valStmts ++ [.StorageLive retLoc]
                      checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false base mBase &&
                      fastEqList (fastEqStatement certEqFuel) termStmts expectedStmts
                | _ => false
            | _ => false
          | _ => false
        | _ => false
  | .Return => termStmts.isEmpty && match mterm with | .Return => true | _ => false
  | .StartUnwind payload ub =>
    termStmts.isEmpty &&
    match mterm with
    | .StartUnwind mPay mUb =>
      mUb == ⟨mkName ub⟩ &&
      checkValueInst T bundle prog tbl cert env promotedSubs localPolyTys payload mPay
    | _ => false
  | .StopUnwind nb =>
    termStmts.isEmpty && match mterm with | .StopUnwind mNb => mNb == ⟨mkName nb⟩ | _ => false
  | .ResumeUnwind =>
    termStmts.isEmpty && match mterm with | .ResumeUnwind => true | _ => false

theorem checkTermInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (inStaticInit : Bool) (blkKind : BbKind)
    (fnBlocks : SpecMap BbName BasicBlock) (fnLocals : SpecMap LocalName Ty)
    (pterm : PolyTerminator) (termStmts : List Statement) (mterm : Terminator)
    (h : checkTermInst T bundle prog tbl cert env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals pterm termStmts mterm = true) :
    TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals pterm termStmts mterm := by
  cases pterm with
  | Goto bid =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    rcases h with ⟨rfl, hnb⟩
    rw [bbName_eq_of_beq hnb]; exact .goto bid
  | Switch val cases fb =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    rcases h with ⟨rfl, ⟨⟨hv, hcmap⟩, hfb⟩⟩
    have hcmap' := fastEqSpecMap_eq (· == ·) (· == ·)
      (fun _ _ hx => beq_iff_eq.mp hx) (fun _ _ hx => bbName_eq_of_beq hx) hcmap
    rw [bbName_eq_of_beq hfb]
    exact .switch val cases fb _ _
      (checkValueInst_sound T bundle prog tbl cert env promotedSubs localPolyTys val _ hv) hcmap'
  | Unreachable =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    subst h; exact .unreachable
  | Intrinsic intr args ret nextOpt =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    rcases h with ⟨rfl, ⟨⟨⟨hi, hargs⟩, hret⟩, hnext⟩⟩
    rw [intrinsicOp_eq_of_beq hi,
        fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) hnext]
    exact .intrinsic intr args ret nextOpt _ _
      (checkValueListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys args _ hargs)
      (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret _ hret)
  | Call callee cc args ret nextOpt unwindOpt =>
    simp only [checkTermInst] at h
    cases hrc : resolveCalleeFull? T bundle env callee with
    | error _ => simp [hrc] at h
    | ok rc =>
      simp only [hrc] at h
      have handleNonDynNoop :
          (termStmts.isEmpty &&
            match mterm with
            | .Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) mCc mArgs mRet mNextOpt mUwOpt =>
              mCc == cc &&
              fastEqOption (· == ·) mNextOpt (nextOpt.map (fun b => ⟨mkName b⟩)) &&
              fastEqOption (· == ·) mUwOpt (unwindOpt.map (fun b => ⟨mkName b⟩)) &&
              checkCalleeInst T bundle prog tbl cert env inStaticInit callee (some fnName) &&
              checkArgListInst T bundle prog tbl cert env promotedSubs localPolyTys args mArgs &&
              checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet
            | _ => false) = true →
          TermInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit blkKind fnBlocks fnLocals
            (.Call callee cc args ret nextOpt unwindOpt) termStmts mterm := by
        intro hc
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        rcases hc with ⟨rfl, hm⟩
        cases mterm <;> try (simp at hm; done)
        rename_i mFnVal mCc mArgs mRet mNextOpt mUwOpt
        cases mFnVal with
        | Constant mc mty =>
          cases mc <;> cases mty <;> try (simp at hm; done)
          rename_i fnName mpt
          cases mpt with
          | FnPtr =>
            simp only [Bool.and_eq_true] at hm
            rcases hm with ⟨⟨⟨⟨⟨hcc, hnext⟩, huw⟩, hcal⟩, hargs⟩, hret⟩
            rw [callingConvention_eq_of_beq hcc,
                fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) hnext,
                fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) huw]
            exact .call callee cc args ret nextOpt unwindOpt fnName mArgs mRet
              (checkCalleeInst_sound T bundle prog tbl cert env inStaticInit callee (some fnName) hcal)
              (checkArgListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys args mArgs hargs)
              (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hret)
          | _ => simp at hm
        | _ => simp at hm
      cases rc with
      | noopDestruct =>
        dsimp only [] at h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨⟨hsplit, hpl⟩, hretOk⟩, hmRet⟩, hterm⟩
        have hterm' := fastEqTerminator_eq certEqFuel hterm
        have hCalNoop : CalleeInst T bundle prog tbl env inStaticInit callee none := .noopDestruct callee hrc
        cases termStmts with
        | nil =>
          dsimp only [] at hpl hretOk hmRet
          cases hsy : synthPlace? T bundle tbl cert env promotedSubs false ret with
          | none => simp [hsy] at hmRet
          | some mRet =>
            simp only [hsy] at hmRet
            exact @TermInst.callNoopDestruct T _ bundle prog tbl env promotedSubs localPolyTys inStaticInit
              blkKind fnBlocks fnLocals (fun _ _ _ _ => (0 : PolyTyId)) callee cc args ret nextOpt unwindOpt
              [] mRet mterm hCalNoop
              (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hmRet)
              ⟨[], [], rfl, Or.inl rfl, Or.inl rfl⟩
              hterm'
        | cons s0 sr0 =>
          cases s0 with
          | PlaceMention mP =>
            cases sr0 with
            | nil =>
              dsimp only [] at hpl hretOk hmRet
              cases hsy : synthPlace? T bundle tbl cert env promotedSubs false ret with
              | none => simp [hsy] at hmRet
              | some mRet =>
                simp only [hsy] at hmRet
                cases args with
                | nil => simp at hpl
                | cons a1 arest =>
                  cases arest with
                  | cons _ _ => simp at hpl
                  | nil =>
                    cases a1 with
                    | InPlace _ => simp at hpl
                    | ByValue v1 =>
                      cases v1 with
                      | AddrOf p ptrTy =>
                        exact @TermInst.callNoopDestruct T _ bundle prog tbl env promotedSubs localPolyTys inStaticInit
                          blkKind fnBlocks fnLocals (fun _ _ _ _ => ptrTy) callee cc [.ByValue (.AddrOf p ptrTy)]
                          ret nextOpt unwindOpt _ mRet mterm hCalNoop
                          (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hmRet)
                          ⟨[.PlaceMention mP], [], rfl,
                            Or.inr ⟨p, mP, rfl,
                              checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys true p mP hpl, rfl⟩,
                            Or.inl rfl⟩
                          hterm'
                      | _ => simp at hpl
            | cons s1 sr1 =>
              cases s1 with
              | Assign mRet rhs =>
                cases rhs with
                | Tuple es mUnitTy =>
                  cases es with
                  | nil =>
                    cases sr1 with
                    | cons _ _ => simp at hsplit
                    | nil =>
                      dsimp only [] at hpl hretOk hmRet
                      have hu := fastEqTy_eq certEqFuel hretOk
                      subst hu
                      cases args with
                      | nil => simp at hpl
                      | cons a1 arest =>
                        cases arest with
                        | cons _ _ => simp at hpl
                        | nil =>
                          cases a1 with
                          | InPlace _ => simp at hpl
                          | ByValue v1 =>
                            cases v1 with
                            | AddrOf p ptrTy =>
                              exact @TermInst.callNoopDestruct T _ bundle prog tbl env promotedSubs localPolyTys inStaticInit
                                blkKind fnBlocks fnLocals (fun _ _ _ _ => ptrTy) callee cc [.ByValue (.AddrOf p ptrTy)]
                                ret nextOpt unwindOpt _ mRet mterm hCalNoop
                                (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hmRet)
                                ⟨[.PlaceMention mP], [.Assign mRet (.Tuple [] unitTy)], rfl,
                                  Or.inr ⟨p, mP, rfl,
                                    checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys true p mP hpl, rfl⟩,
                                  Or.inr rfl⟩
                                hterm'
                            | _ => simp at hpl
                  | cons _ _ => simp at hsplit
                | _ => simp at hsplit
              | _ => simp at hsplit
          | Assign mRet rhs =>
            cases rhs with
            | Tuple es mUnitTy =>
              cases es with
              | nil =>
                cases sr0 with
                | cons _ _ => simp at hsplit
                | nil =>
                  dsimp only [] at hpl hretOk hmRet
                  have hu := fastEqTy_eq certEqFuel hretOk
                  subst hu
                  exact @TermInst.callNoopDestruct T _ bundle prog tbl env promotedSubs localPolyTys inStaticInit
                    blkKind fnBlocks fnLocals (fun _ _ _ _ => (0 : PolyTyId)) callee cc args ret nextOpt unwindOpt
                    _ mRet mterm hCalNoop
                    (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hmRet)
                    ⟨[], [.Assign mRet (.Tuple [] unitTy)], rfl, Or.inl rfl, Or.inr rfl⟩
                    hterm'
              | cons _ _ => simp at hsplit
            | _ => simp at hsplit
          | _ => simp at hsplit
      | mono _ | builtinCopyClone _ _ | staticGlobalGetter _ _ | staticInitAddr _ =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        rcases h with ⟨rfl, hm⟩
        cases mterm <;> try (simp at hm; done)
        rename_i mFnVal mCc mArgs mRet mNextOpt mUwOpt
        cases mFnVal with
        | Constant mc mty =>
          cases mc <;> cases mty <;> try (simp at hm; done)
          rename_i fnName mpt
          cases mpt with
          | FnPtr =>
            simp only [Bool.and_eq_true] at hm
            rcases hm with ⟨⟨⟨⟨⟨hcc, hnext⟩, huw⟩, hcal⟩, hargs⟩, hret⟩
            rw [callingConvention_eq_of_beq hcc,
                fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) hnext,
                fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) huw]
            exact .call callee cc args ret nextOpt unwindOpt fnName mArgs mRet
              (checkCalleeInst_sound T bundle prog tbl cert env inStaticInit callee (some fnName) hcal)
              (checkArgListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys args mArgs hargs)
              (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hret)
          | _ => simp at hm
        | _ => simp at hm
      | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey? =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        rcases h with ⟨rfl, hm⟩
        cases mterm <;> try (simp at hm; done)
        rename_i mFnVal mCc mArgs mRet mNextOpt mUwOpt
        cases mFnVal with
        | Constant mc mty =>
          cases mc <;> cases mty <;> try (simp at hm; done)
          rename_i fnName mpt
          cases mpt with
          | FnPtr =>
            simp only [Bool.and_eq_true] at hm
            rcases hm with ⟨⟨⟨⟨hcc, hnext⟩, huw⟩, hret⟩, hdyn⟩
            rw [callingConvention_eq_of_beq hcc,
                fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) hnext,
                fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) huw]
            cases hb : buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
                mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
                dynAssocTraitArgs dynNonSelfArgKey? with
            | error _ => simp [hb] at hdyn
            | ok spec =>
              rcases spec with ⟨cacheKey, byVal?, trampFn⟩
              cases byVal? with
              | none =>
                simp only [hb, Bool.and_eq_true] at hdyn
                rcases hdyn with ⟨⟨htbl, hfn⟩, hargs⟩
                have htbl' : tbl.dynTrampoline cacheKey = some fnName := by
                  cases hl : tbl.dynTrampoline cacheKey with
                  | none => simp [hl] at htbl
                  | some nm => simp only [hl] at htbl; rw [fnName_eq_of_beq htbl]
                have hget' : prog.functions.get fnName = some trampFn := by
                  cases hg : prog.functions.get fnName with
                  | none => simp [hg] at hfn
                  | some fn =>
                    simp only [hg] at hfn
                    rw [← fastEqFunction_eq certEqFuel hfn]
                have hcal : CalleeInst T bundle prog tbl env inStaticInit callee (some fnName) :=
                  .dynDispatch callee tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
                    dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?
                    cacheKey fnName trampFn hrc hb htbl' hget'
                exact .call callee cc args ret nextOpt unwindOpt fnName mArgs mRet hcal
                  (checkArgListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys args mArgs hargs)
                  (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hret)
              | some rawRecvTy =>
                simp only [hb, Bool.and_eq_true] at hdyn
                rcases hdyn with ⟨⟨htbl, hfn⟩, hbyval⟩
                have htbl' : tbl.dynTrampoline cacheKey = some fnName := by
                  cases hl : tbl.dynTrampoline cacheKey with
                  | none => simp [hl] at htbl
                  | some nm => simp only [hl] at htbl; rw [fnName_eq_of_beq htbl]
                have hget' : prog.functions.get fnName = some trampFn := by
                  cases hg : prog.functions.get fnName with
                  | none => simp [hg] at hfn
                  | some fn =>
                    simp only [hg] at hfn
                    rw [← fastEqFunction_eq certEqFuel hfn]
                cases mArgs with
                | nil => simp at hbyval
                | cons a0 rest =>
                  cases a0 with
                  | InPlace _ => simp at hbyval
                  | ByValue v0 =>
                    cases v0 with
                    | AddrOf recvPlace rawRecvTy' =>
                      simp only [Bool.and_eq_true] at hbyval
                      rw [ptrType_eq_of_beq hbyval.1]
                      exact .callDynByVal callee cc args ret nextOpt unwindOpt
                        tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
                        dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?
                        cacheKey fnName rawRecvTy trampFn recvPlace rest mRet
                        hrc hb htbl' hget'
                        (checkArgListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys args (.InPlace recvPlace :: rest) hbyval.2)
                        (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hret)
                    | _ => simp at hbyval
          | _ => simp at hm
        | _ => simp at hm
  | CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨rfl, hm⟩
    cases mterm <;> try (simp at hm; done)
    rename_i mFnVal mCc mArgs mRet mNextOpt mUwOpt
    simp only [Bool.and_eq_true] at hm
    rcases hm with ⟨⟨⟨⟨⟨hcc, hnext⟩, huw⟩, hfn⟩, hargs⟩, hret⟩
    rw [callingConvention_eq_of_beq hcc,
        fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) hnext,
        fastEqOption_eq _ (fun _ _ hx => bbName_eq_of_beq hx) huw]
    exact .callIndirect fnVal cc args ret nextOpt unwindOpt mFnVal mArgs mRet
      (checkValueInst_sound T bundle prog tbl cert env promotedSubs localPolyTys fnVal mFnVal hfn)
      (checkArgListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys args mArgs hargs)
      (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false ret mRet hret)
  | Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads =>
    simp only [checkTermInst] at h
    cases hrc : resolveCalleeFull? T bundle env callee with
    | error _ => simp [hrc] at h
    | ok rc =>
      cases hnd : dropCalleeNeedsDrop? T bundle env callee rc with
      | error _ => simp [hrc, hnd] at h
      | ok needsDrop =>
        cases needsDrop with
        | false =>
          simp only [hrc, hnd] at h
          cases termStmts with
          | nil => simp at h
          | cons s0 remDeads =>
            cases s0 with
            | PlaceMention mPlace =>
              cases mterm <;> try (simp at h; done)
              rename_i nb
              simp only [Bool.and_eq_true] at h
              rw [bbName_eq_of_beq h.1.1,
                  fastEqList_eq _ (fun _ _ hx => fastEqStatement_eq certEqFuel hx) h.1.2]
              exact .dropNoop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
                rc mPlace hrc hnd
                (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys true place mPlace h.2)
            | _ => simp at h
        | true =>
          simp only [hrc, hnd] at h
          cases mterm <;> try (simp at h; done)
          rename_i fnVal cc mArgs mRet mNextOpt mUwOpt
          cases fnVal with
          | Constant mc mty =>
            cases mc <;> cases mty <;> try (simp at h; done)
            rename_i fnName mpt
            cases mpt with
            | FnPtr =>
              cases cc <;> try (simp at h; done)
              cases mArgs with
              | nil => simp at h
              | cons a0 arest =>
                cases arest with
                | cons _ _ => simp at h
                | nil =>
                  cases a0 with
                  | InPlace _ => simp at h
                  | ByValue v0 =>
                    cases v0 with
                    | AddrOf mPlace pt =>
                      cases pt with
                      | Raw mk =>
                        cases mRet with
                        | Local retLoc' =>
                          cases mNextOpt with
                          | none => simp at h
                          | some afterBb =>
                            cases termStmts with
                            | nil => simp at h
                            | cons s0 srest =>
                              cases s0 with
                              | StorageLive loc0 =>
                                cases srest with
                                | nil =>
                                  simp only [Bool.and_eq_true] at h
                                  rcases h with ⟨⟨⟨⟨⟨hloc, hcal⟩, hmk⟩, hpl⟩, hrl⟩, hab, huw⟩
                                  have hloc' := localName_eq_of_beq hloc
                                  subst hloc'
                                  have hrmk : resolveMetaKind? T bundle env ty = .ok mk := by
                                    cases hr : resolveMetaKind? T bundle env ty with
                                    | error _ => simp [hr] at hmk
                                    | ok mk' => simp only [hr] at hmk; rw [pointerMetaKind_eq_of_beq hmk]
                                  have hrl' : fnLocals.get loc0 = some unitTy := by
                                    cases hg : fnLocals.get loc0 with
                                    | none => simp [hg] at hrl
                                    | some rty => simp only [hg] at hrl; rw [fastEqTy_eq certEqFuel hrl]
                                  have hab' : fnBlocks.get afterBb = some {
                                      statements := .StorageDead loc0 :: ((placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩),
                                      terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind } := by
                                    cases hg : fnBlocks.get afterBb with
                                    | none => simp [hg] at hab
                                    | some ab => simp only [hg] at hab; rw [fastEqBasicBlock_eq certEqFuel hab]
                                  refine .dropDirect place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
                                    rc fnName mk mPlace loc0 afterBb mUwOpt hrc hnd
                                    (checkCalleeInst_sound T bundle prog tbl cert env inStaticInit callee (some fnName) hcal)
                                    hrmk
                                    (checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys true place mPlace hpl)
                                    hrl' ⟨hab', ?_⟩
                                  cases unwindBlock with
                                  | none => cases mUwOpt <;> first | trivial | simp at huw
                                  | some u =>
                                    cases mUwOpt with
                                    | none => simp at huw
                                    | some uwBb =>
                                      dsimp only [] at huw
                                      cases hg : fnBlocks.get uwBb with
                                      | none => simp [hg] at huw
                                      | some uwb =>
                                        simp only [hg] at huw
                                        exact ⟨uwb.kind, by rw [← fastEqBasicBlock_eq certEqFuel huw]; exact hg⟩
                                | cons s1 srest2 =>
                                  cases s1 with
                                  | Assign lhs stageLoadExpr =>
                                    cases lhs with
                                    | Local tmpLoc' =>
                                      cases mPlace with
                                      | Local tmpLoc'' =>
                                        simp only [Bool.and_eq_true] at h
                                        rcases h with ⟨⟨⟨ht1, ht2⟩, hcal⟩, hrest⟩
                                        have ht1' := localName_eq_of_beq ht1
                                        have ht2' := localName_eq_of_beq ht2
                                        subst ht1'; subst ht2'
                                        cases hmty : resolvePolyTy? T bundle env ty with
                                        | error _ => simp [hmty] at hrest
                                        | ok mTy =>
                                          cases hlay : mTy.layout? T with
                                          | none => simp [hmty, hlay] at hrest
                                          | some lay =>
                                            cases lay with
                                            | Slice _ _ | TraitObject _ | Tuple _ _ => simp [hmty, hlay] at hrest
                                            | Sized mSz mAl =>
                                              simp only [hmty, hlay, Bool.and_eq_true] at hrest
                                              rcases hrest with ⟨⟨⟨⟨⟨hraw, htl⟩, hrl⟩, hab⟩, huw⟩, hpack⟩
                                              have hraw' : PtrType.Raw mk = .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind) := by
                                                simpa [hlay] using ptrType_eq_of_beq hraw
                                              have htl' : fnLocals.get loc0 = some mTy := by
                                                cases hg : fnLocals.get loc0 with
                                                | none => simp [hg] at htl
                                                | some tty =>
                                                  simp only [hg] at htl
                                                  rw [← fastEqTy_eq certEqFuel htl]
                                              have hrl' : fnLocals.get retLoc' = some unitTy := by
                                                cases hg : fnLocals.get retLoc' with
                                                | none => simp [hg] at hrl
                                                | some rty =>
                                                  simp only [hg] at hrl
                                                  rw [← fastEqTy_eq certEqFuel hrl]
                                              have hab' : fnBlocks.get afterBb = some {
                                                  statements := .StorageDead loc0 :: .StorageDead retLoc' ::
                                                    ((placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => Statement.StorageDead ⟨mkName l⟩),
                                                  terminator := .Goto ⟨mkName nextBlock⟩, kind := blkKind } := by
                                                cases hg : fnBlocks.get afterBb with
                                                | none => simp [hg] at hab
                                                | some ab =>
                                                  simp only [hg] at hab
                                                  rw [← fastEqBasicBlock_eq certEqFuel hab]
                                              have hstage' :
                                                  (let valStmts := if tyNeedsValidate mTy then [Statement.Validate (.Local loc0) false] else []
                                                   ∃ sle deinitStmts,
                                                     .StorageLive loc0 :: .Assign (.Local loc0) stageLoadExpr :: srest2 =
                                                       [.StorageLive loc0, .Assign (.Local loc0) sle] ++ deinitStmts ++ valStmts ++ [.StorageLive retLoc'] ∧
                                                     ((packedSub? = none ∧
                                                       ∃ mStagePlace, PlaceInst T bundle prog tbl env promotedSubs localPolyTys place mStagePlace ∧
                                                         sle = .Load mStagePlace ∧
                                                         deinitStmts = [.Deinit (.Deref (.AddrOf mStagePlace (.Raw .None)) (.Array (.Int u8IntTy) mSz.bytes))]) ∨
                                                      (∃ base fromIdx count mBase,
                                                        packedSub? = some (base, fromIdx, count) ∧
                                                        PlaceInst T bundle prog tbl env promotedSubs localPolyTys base mBase ∧
                                                        (let usizeTy : Ty := .Int (IntType.usizeTy T)
                                                         let elemPlaces := (List.range count).map fun i =>
                                                           PlaceExpr.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy)
                                                         sle = .Tuple (elemPlaces.map ValueExpr.Load) mTy ∧
                                                         deinitStmts = match mTy with
                                                           | .Array elemTy _ =>
                                                             match elemTy.layout? T with
                                                             | some (.Sized elemSz _) =>
                                                               elemPlaces.map fun ep => Statement.Deinit (.Deref (.AddrOf ep (.Raw .None)) (.Array (.Int u8IntTy) elemSz.bytes))
                                                             | _ => []
                                                           | _ => [])))) := by
                                                cases hsub : packedSub? with
                                                | none =>
                                                  simp only [hsub] at hpack
                                                  cases stageLoadExpr <;> try (simp at hpack; done)
                                                  rename_i mStagePlace
                                                  simp only [Bool.and_eq_true] at hpack
                                                  have hstmts := fastEqList_eq _ (fun _ _ hx => fastEqStatement_eq certEqFuel hx) hpack.2
                                                  refine ⟨.Load mStagePlace, _, hstmts, Or.inl ⟨rfl, mStagePlace, ?_, rfl, rfl⟩⟩
                                                  exact checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false place mStagePlace hpack.1
                                                | some psub =>
                                                  rcases psub with ⟨base, fromIdx, count⟩
                                                  simp only [hsub] at hpack
                                                  cases hmbase : (match stageLoadExpr with
                                                      | .Tuple (.Load (.Index mBase _) :: _) _ => some mBase
                                                      | _ => synthPlace? T bundle tbl cert env promotedSubs false base) with
                                                  | none => simp [hmbase] at hpack
                                                  | some mBase =>
                                                    simp only [hmbase, Bool.and_eq_true] at hpack
                                                    have hstmts := fastEqList_eq _ (fun _ _ hx => fastEqStatement_eq certEqFuel hx) hpack.2
                                                    refine ⟨_, _, hstmts, Or.inr ⟨base, fromIdx, count, mBase, rfl, ?_, rfl, rfl⟩⟩
                                                    exact checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false base mBase hpack.1
                                              refine .dropStaged place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads
                                                rc fnName mTy mSz (.Raw mk) loc0 retLoc'
                                                (.StorageLive loc0 :: .Assign (.Local loc0) stageLoadExpr :: srest2)
                                                afterBb mUwOpt hrc hnd
                                                (checkCalleeInst_sound T bundle prog tbl cert env inStaticInit callee (some fnName) hcal)
                                                hmty ⟨mAl, hlay⟩ hraw' htl' hrl' hstage' ⟨hab', ?_⟩
                                              cases unwindBlock with
                                              | none => cases mUwOpt <;> first | trivial | simp at huw
                                              | some u =>
                                                cases mUwOpt with
                                                | none => simp at huw
                                                | some uwBb =>
                                                  dsimp only [] at huw
                                                  cases hg : fnBlocks.get uwBb with
                                                  | none => simp [hg] at huw
                                                  | some uwb =>
                                                    simp only [hg] at huw
                                                    exact ⟨uwb.kind, by rw [← fastEqBasicBlock_eq certEqFuel huw]; exact hg⟩
                                      | _ => simp at h
                                    | _ => simp at h
                                  | _ => simp at h
                              | _ => simp at h
                        | _ => simp at h
                      | _ => simp at h
                    | _ => simp at h
            | _ => simp at h
          | _ => simp at h
  | Return =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    subst h; exact .«return»
  | StartUnwind payload ub =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    rcases h with ⟨rfl, ⟨hub, hp⟩⟩
    rw [bbName_eq_of_beq hub]
    exact .startUnwind payload ub _
      (checkValueInst_sound T bundle prog tbl cert env promotedSubs localPolyTys payload _ hp)
  | StopUnwind nb =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    rcases h with ⟨rfl, hnb⟩
    rw [bbName_eq_of_beq hnb]; exact .stopUnwind nb
  | ResumeUnwind =>
    simp only [checkTermInst, Bool.and_eq_true, List.isEmpty_iff] at h
    cases mterm <;> simp at h
    subst h; exact .resumeUnwind

private def splitTermStmts (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (fnBlocks : SpecMap BbName BasicBlock)
    (pterm : PolyTerminator) (mterm : Terminator) (stmts : List Statement) :
    Option (List Statement × List Statement) :=
  match pterm with
  | .Call callee _ args _ _ _ =>
    match (resolveCalleeFull? T bundle env callee).toOption with
    | some .noopDestruct =>
      let (stmts1, assignTail) :=
        match stmts.getLast? with
        | some (s@(.Assign _ (.Tuple [] _))) => (stmts.dropLast, [s])
        | _ => (stmts, [])
      let hasAddrArg := match args with | [.ByValue (.AddrOf _ _)] => true | _ => false
      let (headStmts, placeTail) :=
        if hasAddrArg then
          match stmts1.getLast? with
          | some (s@(.PlaceMention _)) => (stmts1.dropLast, [s])
          | _ => (stmts1, [])
        else (stmts1, [])
      some (headStmts, placeTail ++ assignTail)
    | _ => some (stmts, [])
  | .Drop _ _ callee _nextBlock _ _ _ placeDeads =>
    match (resolveCalleeFull? T bundle env callee).toOption with
    | none => none
    | some rc =>
      match (dropCalleeNeedsDrop? T bundle env callee rc).toOption with
      | none => none
      | some false =>
        let expectedDeadsLen := (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).length
        let n := 1 + expectedDeadsLen
        if stmts.length ≥ n then
          some (stmts.take (stmts.length - n), stmts.drop (stmts.length - n))
        else none
      | some true =>
        match mterm with
        | .Call _ .Rust [.ByValue (.AddrOf mPlace _)] (.Local retLoc) (some afterBb) _ =>
          match fnBlocks.get afterBb with
          | none => none
          | some ab =>
            match mPlace, ab.statements with
            | .Local tmpLoc, .StorageDead dead0 :: .StorageDead dead1 :: _ =>
              if dead0 == tmpLoc && dead1 == retLoc then
                -- Staged drop: split at the last `.StorageLive tmpLoc`
                let rec findLastStorageLive (idx : Nat) (best : Option Nat) : List Statement → Option Nat
                  | [] => best
                  | (.StorageLive l) :: rest =>
                    findLastStorageLive (idx + 1) (if l == tmpLoc then some idx else best) rest
                  | _ :: rest => findLastStorageLive (idx + 1) best rest
                match findLastStorageLive 0 none stmts with
                | some splitIdx => some (stmts.take splitIdx, stmts.drop splitIdx)
                | none => none
              else
                if stmts.length ≥ 1 then
                  some (stmts.take (stmts.length - 1), stmts.drop (stmts.length - 1))
                else none
            | _, _ =>
              if stmts.length ≥ 1 then
                some (stmts.take (stmts.length - 1), stmts.drop (stmts.length - 1))
              else none
        | _ => none
  | _ => some (stmts, [])

private theorem splitTermStmts_append (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (fnBlocks : SpecMap BbName BasicBlock)
    (pterm : PolyTerminator) (mterm : Terminator) (stmts headStmts termStmts : List Statement)
    (h : splitTermStmts T bundle env promotedSubs fnBlocks pterm mterm stmts = some (headStmts, termStmts)) :
    headStmts ++ termStmts = stmts := by
  have take_dropLast : ∀ (xs : List Statement) (s : Statement),
      xs.getLast? = some s → xs.dropLast ++ [s] = xs := by
    intro xs s hs
    induction xs with
    | nil => simp at hs
    | cons x rest ih =>
      cases rest with
      | nil => simp at hs; subst hs; rfl
      | cons y ys =>
        have hs' : (y :: ys).getLast? = some s := by simpa using hs
        simp [List.dropLast, ih hs']
  unfold splitTermStmts at h
  cases pterm with
  | Call callee _ args _ _ _ =>
    cases hrc : (resolveCalleeFull? T bundle env callee).toOption with
    | none => simp only [hrc] at h; cases h; simp
    | some rc =>
      cases rc with
      | noopDestruct =>
        simp only [hrc] at h
        have h1 : ∀ (stmts1 assignTail : List Statement),
            (stmts1, assignTail) = (match stmts.getLast? with
              | some (s@(.Assign _ (.Tuple [] _))) => (stmts.dropLast, [s])
              | _ => (stmts, [])) →
            stmts1 ++ assignTail = stmts := by
          intro stmts1 assignTail heq
          cases hgl : stmts.getLast? with
          | none => simp [hgl] at heq; rcases heq with ⟨rfl, rfl⟩; simp
          | some s =>
            cases s with
            | Assign d v =>
              cases v with
              | Tuple es t =>
                cases es with
                | nil => simp [hgl] at heq; rcases heq with ⟨rfl, rfl⟩; exact take_dropLast stmts _ hgl
                | cons _ _ => simp [hgl] at heq; rcases heq with ⟨rfl, rfl⟩; simp
              | _ => simp [hgl] at heq; rcases heq with ⟨rfl, rfl⟩; simp
            | _ => simp [hgl] at heq; rcases heq with ⟨rfl, rfl⟩; simp
        generalize hpair : (match stmts.getLast? with
          | some (s@(.Assign _ (.Tuple [] _))) => (stmts.dropLast, [s])
          | _ => (stmts, [])) = p1 at h
        rcases p1 with ⟨stmts1, assignTail⟩
        have hst1 := h1 stmts1 assignTail hpair.symm
        split at h
        · cases hgl : stmts1.getLast? with
          | none =>
            simp [hgl] at h; rcases h with ⟨rfl, rfl⟩; simpa using hst1
          | some s =>
            cases s with
            | PlaceMention mp =>
              simp [hgl] at h
              rcases h with ⟨rfl, rfl⟩
              have htd := take_dropLast stmts1 (.PlaceMention mp) hgl
              rw [← hst1, ← htd]; simp [List.append_assoc]
            | _ =>
              simp [hgl] at h; rcases h with ⟨rfl, rfl⟩; simpa using hst1
        · simp at h; rcases h with ⟨rfl, rfl⟩; simpa using hst1
      | _ => simp only [hrc] at h; cases h; simp
  | Drop _ _ callee _ _ _ _ _ =>
    cases hrc : (resolveCalleeFull? T bundle env callee).toOption with
    | none => simp [hrc] at h
    | some rc =>
      cases hnd : (dropCalleeNeedsDrop? T bundle env callee rc).toOption with
      | none => simp [hrc, hnd] at h
      | some nd =>
        cases nd with
        | false =>
          simp only [hrc, hnd] at h
          split at h
          · cases h; exact List.take_append_drop _ stmts
          · simp at h
        | true =>
          simp only [hrc, hnd] at h
          cases mterm <;> try (simp at h; done)
          rename_i fnVal cc mArgs mRet mNext mUw
          cases cc <;> try (simp at h; done)
          cases mArgs <;> try (simp at h; done)
          rename_i a0 arest
          cases arest <;> try (simp at h; done)
          cases a0 <;> try (simp at h; done)
          rename_i v0
          cases v0 <;> try (simp at h; done)
          rename_i mPl pt
          cases mRet <;> try (simp at h; done)
          cases mNext <;> try (simp at h; done)
          rename_i afterBb
          dsimp only [] at h
          cases hget : fnBlocks.get afterBb with
          | none => simp [hget] at h
          | some ab =>
            simp only [hget] at h
            cases mPl with
            | Deref _ _ | Field _ _ | Index _ _ | Downcast _ _ =>
              dsimp only [] at h
              split at h <;> (try cases h) <;> exact List.take_append_drop _ stmts
            | Local tmpLoc =>
              cases hst : ab.statements with
              | nil =>
                simp only [hst] at h; split at h <;> (try cases h) <;> exact List.take_append_drop _ stmts
              | cons d0 ds =>
                cases d0 <;> try (simp only [hst] at h; split at h <;> (try cases h) <;> exact List.take_append_drop _ stmts)
                cases ds with
                | nil =>
                  simp only [hst] at h; split at h <;> (try cases h) <;> exact List.take_append_drop _ stmts
                | cons d1 drest =>
                  cases d1 <;> try (simp only [hst] at h; split at h <;> (try cases h) <;> exact List.take_append_drop _ stmts)
                  simp only [hst] at h
                  split at h
                  · split at h
                    · cases h; exact List.take_append_drop _ stmts
                    · simp at h
                  · split at h
                    · cases h; exact List.take_append_drop _ stmts
                    · simp at h
  | _ => cases h; simp

private def checkMentionStmts (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId)) :
    List PolyPlaceExpr → List Statement → Bool
  | [], [] => true
  | dp :: dps, (.PlaceMention mp) :: ms =>
    checkPlaceInstCore T bundle prog tbl cert env promotedSubs localPolyTys false dp mp &&
    checkMentionStmts T bundle prog tbl cert env promotedSubs localPolyTys dps ms
  | _, _ => false

private theorem checkMentionStmts_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId)) :
    ∀ (dps : List PolyPlaceExpr) (ms : List Statement),
      checkMentionStmts T bundle prog tbl cert env promotedSubs localPolyTys dps ms = true →
      ∃ mps : List PlaceExpr,
        ms = mps.map Statement.PlaceMention ∧
        ∀ mp ∈ mps, ∃ p, PlaceInst T bundle prog tbl env promotedSubs localPolyTys p mp
  | [], [], _ => ⟨[], rfl, fun _ hm => by cases hm⟩
  | dp :: dps, (.PlaceMention mp) :: ms, h => by
    simp only [checkMentionStmts, Bool.and_eq_true] at h
    obtain ⟨mps, hmps, hall⟩ := checkMentionStmts_sound T bundle prog tbl cert env promotedSubs localPolyTys dps ms h.2
    refine ⟨mp :: mps, by simp [hmps], ?_⟩
    intro x hx
    cases hx with
    | head =>
      exact ⟨dp, checkPlaceInstCore_sound T bundle prog tbl cert env promotedSubs localPolyTys false dp mp h.1⟩
    | tail _ ht => exact hall x ht
  | [], _ :: _, h | _ :: _, [], h | _ :: _, (.Assign _ _) :: _, h
  | _ :: _, (.SetDiscriminant _ _) :: _, h | _ :: _, (.Validate _ _) :: _, h
  | _ :: _, (.Deinit _) :: _, h | _ :: _, (.StorageLive _) :: _, h
  | _ :: _, (.StorageDead _) :: _, h => by simp [checkMentionStmts] at h

def checkBlockInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (inStaticInit : Bool) (fnBlocks : SpecMap BbName BasicBlock) (fnLocals : SpecMap LocalName Ty)
    (pbb : PolyBasicBlock) (bb : BasicBlock) : Bool :=
  (bb.kind == pbb.kind) &&
  match splitTermStmts T bundle env promotedSubs fnBlocks pbb.terminator bb.terminator bb.statements,
        collectTermDiscPlaces? T bundle env pbb.terminator with
  | some (headStmts, termStmts), some termDps =>
    let k := termDps.length
    headStmts.length ≥ k &&
    let preStmts := headStmts.take (headStmts.length - k)
    let mentionStmts := headStmts.drop (headStmts.length - k)
    checkStmtListInst T bundle prog tbl cert env promotedSubs localPolyTys fnLocals pbb.statements preStmts &&
    checkMentionStmts T bundle prog tbl cert env promotedSubs localPolyTys termDps mentionStmts &&
    checkTermInst T bundle prog tbl cert env promotedSubs localPolyTys inStaticInit pbb.kind
      fnBlocks fnLocals pbb.terminator termStmts bb.terminator
  | _, _ => false

theorem checkBlockInst_sound (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (cert : MonoCert) (env : MonoEnv)
    (promotedSubs : List (Nat × GlobalName × Ty)) (localPolyTys : List (Nat × PolyTyId))
    (inStaticInit : Bool) (fnBlocks : SpecMap BbName BasicBlock) (fnLocals : SpecMap LocalName Ty)
    (pbb : PolyBasicBlock) (bb : BasicBlock)
    (h : checkBlockInst T bundle prog tbl cert env promotedSubs localPolyTys inStaticInit fnBlocks fnLocals pbb bb = true) :
    BlockInst T bundle prog tbl env promotedSubs localPolyTys inStaticInit fnBlocks fnLocals pbb bb := by
  unfold checkBlockInst at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hk, hrest⟩
  cases hsp : splitTermStmts T bundle env promotedSubs fnBlocks pbb.terminator bb.terminator bb.statements with
  | none => simp [hsp] at hrest
  | some ht =>
    rcases ht with ⟨headStmts, termStmts⟩
    cases htd : collectTermDiscPlaces? T bundle env pbb.terminator with
    | none => simp [hsp, htd] at hrest
    | some termDps =>
      simp only [hsp, htd, Bool.and_eq_true] at hrest
      have hlen : decide (headStmts.length ≥ termDps.length) = true := hrest.1
      have hpre := hrest.2.1.1
      have hment := hrest.2.1.2
      have hterm := hrest.2.2
      obtain ⟨mps, hmps, hall⟩ :=
        checkMentionStmts_sound T bundle prog tbl cert env promotedSubs localPolyTys termDps
          (headStmts.drop (headStmts.length - termDps.length)) hment
      have hsplit : bb.statements =
          headStmts.take (headStmts.length - termDps.length) ++ (mps.map Statement.PlaceMention) ++ termStmts := by
        rw [← hmps, List.take_append_drop]
        exact (splitTermStmts_append T bundle env promotedSubs fnBlocks pbb.terminator bb.terminator
          bb.statements headStmts termStmts hsp).symm
      exact {
        stmts_split := ⟨headStmts.take (headStmts.length - termDps.length), mps, termStmts,
          hsplit,
          checkStmtListInst_sound T bundle prog tbl cert env promotedSubs localPolyTys fnLocals pbb.statements _ hpre,
          hall,
          checkTermInst_sound T bundle prog tbl cert env promotedSubs localPolyTys inStaticInit pbb.kind
            fnBlocks fnLocals pbb.terminator termStmts bb.terminator hterm⟩
        kind_eq := bbKind_eq_of_beq hk
      }


end MiniRust.Poly
