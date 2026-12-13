/-
  Mode-2 Borrow-Generalized `core::mem::swap<&'2 mut U>` (`Aeneas.Stdlib.MemSwapMutRefMode2WP`),
  companion to `MemSwapMode2WP` (`2B.2`):
  - Slot-index-aware `IndexedDagWirePreds` (`k : Nat`) & `memSwapMutRefMode2FnSpec`
    (plus uniform collapse lemma `memSwapMutRefMode2FnSpec_of_uniform` for `[B3a]`).
  - `memSwapMutRefITree`, `memSwap_mutRef_mode2FnSpec_of_core`,
    `mkMemSwapMutRefMode2Entry`, and `mkMemSwapMutRefMode2Entry_sound_indexed`.
-/
import Proofs.Aeneas.Stdlib.MemSwapMode2WP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

section MemSwapMutRefMode2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem elemOwnHiPlace_ptr_inbounds_acc (H_U : HiTyRel T GF Eff pc)
    (hsized : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (x : H_U.HiTy) (v : LLBCVal) :
    let sz := sliceElemSz H_U hsized
    H_U.ownHiPlace γt p x v ∗ live_place_inbounds T p sz ⊢@{IProp GF}
      ∃ dq_al : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_al ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer sz.bytes dq_al ={⊤}=∗
          ∃ v' : LLBCVal, H_U.ownHiPlace γt p x v') := by
  dsimp only
  obtain ⟨sz, al, hlay_ty, hlay_pt, _⟩ := hiTyRel_sized_layout H_U hsized
  have hsz_eq : sliceElemSz H_U hsized = sz := by
    have h := sliceElem_layout H_U hsized; rw [hlay_ty] at h; cases h; rfl
  rw [hsz_eq]
  by_cases hzero : sz.bytesNat = 0
  · iintro ⟨Hown, _⟩
    have hsz0 : sz.bytes = 0 := by change (sz.raw : Int) = 0; exact_mod_cast hzero
    iexists .discard
    isplitr [Hown]
    · unfold ptr_inbounds_alive; rw [hsz0]; simp only [↓reduceIte]; itrivial
    · iintro _; imodintro; iexists v; iexact Hown
  · have hsz_pos : 0 < sz.bytesNat := Nat.pos_of_ne_zero hzero
    iintro ⟨Hown, #Hinb⟩
    icases H_U.hi_load_val_hiPlace γt p x v hsized $$ Hown with ⟨%mv, Hpts, _, Hmv⟩
    icases live_place_pts_with_alive_acc pc.env p (.own 1) mv H_U.semInterp.resolvedTy.ty
        sz al hlay_ty hsz_pos $$ Hpts with
      ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, _⟩, #Hinfo0, Hraw0, Hal0, Hclose_pts0⟩
    have hinb_unfold : live_place_inbounds (T := T) (GF := GF) p sz =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hzero, ↓reduceIte]
    have hinb' : live_place_inbounds (T := T) (GF := GF) p sz ⊢
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + sz.bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by rw [hinb_unfold]
    icases hinb' $$ Hinb with ⟨%id1, %kind1, %ba1, %asz1, %aal1, ⟨%hprov1, %hge1, %hle1⟩, #Hinfo1⟩
    have hid_eq : id0 = id1 := by rw [hprov0] at hprov1; cases hprov1; rfl
    subst hid_eq
    ihave %heq_info := alloc_info_agree (T := T) id0 kind0 kind1 ba0 ba1 asz0 asz1 aal0 aal1 $$
      Hinfo0 Hinfo1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_info
    have hsz_gt : 0 < sz.bytes := by change (0 : Int) < (sz.raw : Int); exact_mod_cast hsz_pos
    have hsz_ne : sz.bytes ≠ 0 := Int.ne_of_gt hsz_gt
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF) p.ptr.thin_pointer sz.bytes dq' : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + (sz.bytes.natAbs : Int) ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal ∗
          alloc_alive (T := T) id kind asz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [hsz_ne, hsz_gt, ↓reduceIte]
    let dq_al := scaleDFrac (.own 1) (qpMulNat sz.bytesNat hsz_pos (qp_nat_inv_default asz0.bytesNat))
    iexists dq_al
    isplitl [Hal0]
    · rw [hpi_eq dq_al]
      have hnatabs : (sz.bytes.natAbs : Int) = sz.bytes := Int.natAbs_of_nonneg (Int.le_of_lt hsz_gt)
      iexists id0, kind0, ba0, asz0, aal0
      isplitr; · ipureintro; exact ⟨hprov1, hge1, hnatabs ▸ hle1⟩
      iframe Hinfo1 Hal0
    · rw [hpi_eq dq_al]
      iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hi', Hal'⟩
      have hid' : id0 = id' := by rw [hprov0] at hprov'; cases hprov'; rfl
      subst hid'
      ihave %heq' := alloc_info_agree (T := T) id0 kind0 k' ba0 ba' asz0 asz' aal0 aal' $$ Hinfo1 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      ihave Hpts' := Hclose_pts0 $$ Hraw0 Hal'
      imod (hi_store_val_hiPlace_top H_U γt p x mv hsized) $$ [Hpts' Hmv] with ⟨%v', Hown'⟩
      · iframe Hpts' Hmv
      imodintro; iexists v'; iexact Hown'

/-- Slot-index-aware DAG wire predicates (`k : Nat` = 0-based position in wire slice). -/
structure IndexedDagWirePreds (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) : Type 2 where
  mainInWire  : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)
  mainOutWire : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)
  pipeInWire  : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)
  pipeOutWire : RegionVar → Nat → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)

/-- Embed uniform `OwnStateSpecs.DagWirePreds` cleanly into `IndexedDagWirePreds` (`[B3a]` link). -/
def IndexedDagWirePreds.ofUniform {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (w : DagWirePreds T GF Eff pc ctx) : IndexedDagWirePreds T GF Eff pc ctx where
  mainInWire  ρ _ := w.mainInWire ρ
  mainOutWire ρ _ := w.mainOutWire ρ
  pipeInWire  ρ _ := w.pipeInWire ρ
  pipeOutWire ρ _ := w.pipeOutWire ρ

noncomputable def IndexedOwnMainSlotTuple {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (dirLen projLen nestLen : Nat)
    (dirBinds nestBinds : List (MutPlaceBind T GF Eff pc))
    (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF)
    (slots : List (Σ τ : SymTy, ctx.carrier τ)) : IProp GF :=
  let s_dir := slots.take dirLen
  let after_dir := slots.drop dirLen
  let s_proj := after_dir.take projLen
  let after_proj := after_dir.drop projLen
  let s_nest := after_proj.take nestLen
  let s_wire := after_proj.drop nestLen
  iprop(OwnMutBindSlotsExact env ctx bridge γt dirBinds s_dir ∗
    OwnProjAdtSlotsExact ctx s_proj ∗
    OwnMutBindSlotsExact env ctx bridge γt nestBinds s_nest ∗
    [∗list] k ↦ p ∈ s_wire, wirePred k p.1 p.2)

noncomputable def IndexedMainBackClosureSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : IndexedDagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap) : IProp GF :=
  let inDirLen := (info.sig.output.directMutSlotTysAt ρ).length
  let inProjLen := (info.sig.output.projMutSlotTysAt ρ).length
  let inNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
  let outDirLen := (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
  let outProjLen := (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
  let outNestLen := (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
  iprop(∀ (a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier))
      (Ψ_back : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) → IProp GF),
    NaPool γt (↑unsyncN) -∗
    IndexedOwnMainSlotTuple env ctx bridge γt inDirLen inProjLen inNestLen
      (retCur.mutBinds ρ) (retCur.nestedMutBinds ρ) (wirePreds.mainInWire ρ)
      (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in) -∗
    (∀ a_out,
      NaPool γt (↑unsyncN) -∗
      IndexedOwnMainSlotTuple env ctx bridge γt outDirLen outProjLen outNestLen
        (binds.mutBinds ρ) (binds.nestedMutBinds ρ) (wirePreds.mainOutWire ρ)
        (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out) -∗
      Ψ_back a_out) -∗
    wpWith (MSpecs γt) ⊤ TermPost (cl a_in) Ψ_back)

noncomputable def IndexedPipeBackClosureSpec {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : IndexedDagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap) : IProp GF :=
  let inNestLen := (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length
  let outNestLen := (info.sig.output.nestedMutInnerSlotsAt ρ).length
  iprop(∀ (a_in : rightProdType ((pipeInSlotTysAt info ρ).map ctx.carrier))
      (Ψ_pipe : rightProdType ((pipeOutSlotTysAt info ρ).map ctx.carrier) → IProp GF),
    NaPool γt (↑unsyncN) -∗
    OwnMutBindSlotsExact env ctx bridge γt (binds.nestedMutBinds ρ)
      ((unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).take inNestLen) -∗
    ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).drop inNestLen,
      wirePreds.pipeInWire ρ k p.1 p.2) -∗
    (∀ a_out,
      NaPool γt (↑unsyncN) -∗
      OwnMutBindSlotsExact env ctx bridge γt (retCur.nestedMutBinds ρ)
        ((unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).take outNestLen) -∗
      ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).drop outNestLen,
        wirePreds.pipeOutWire ρ k p.1 p.2) -∗
      Ψ_pipe a_out) -∗
    wpWith (MSpecs γt) ⊤ TermPost (cl a_in) Ψ_pipe)

noncomputable def IndexedBackTupleSpecAux {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : IndexedDagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) :
    (regs : List RegionVar) →
    rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)) →
    IProp GF
  | [], _ => iprop(emp)
  | [ρ], br =>
    if hni : info.sig.nestedInnerRegions.contains ρ then
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; exact ite_eq_left_of_eq_true _ _ (eq_true hni)) br
      iprop(IndexedPipeBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ p.1 ∗
        IndexedMainBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ p.2)
    else
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; exact ite_eq_right_of_eq_false _ _ (eq_false hni)) br
      IndexedMainBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ cl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl) =>
    iprop(IndexedBackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur wirePreds γt [ρ₁] br₁ ∗
      IndexedBackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur wirePreds γt (ρ₂ :: rest) tl)
termination_by regs _ => regs.length

noncomputable def IndexedOwnCallRetAndBacks {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : IndexedDagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId)
    (res :
      if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output)
    (rv : MrValue) : IProp GF :=
  match hmut : info.sig.hasNonStaticMutSignature with
  | true =>
    let pair : ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
      cast (by simp [hmut]) res
    iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt pair.1 rv ∗
      IndexedBackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur wirePreds γt info.outlivesDagOrder pair.2 ∗
      ShrReturnWands binds retCur γt)
  | false =>
    let a_ret : ctx.carrier info.sig.output := cast (by simp [hmut]) res
    iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
      ShrReturnWands binds retCur γt)

/-- Mode-2 `LFnSpec` with slot-index-aware `IndexedDagWirePreds` (sound for non-commutative
    2-slot wires `[s, s]` at `'2` in `core::mem::swap<&'2 mut U>`). -/
noncomputable def memSwapMutRefMode2FnSpec
    {krate : Crate} {fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (numTraitClauses : Nat := 0)
    (callerOutlives : List (RegionVar × RegionVar) := [])
    (f_mode2 :
      let info := mode2SigInfo sig_poly gs numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo sig_poly gs numTraitClauses callerOutlives))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) : LFnSpec GF where
  Pre γt args := iprop(
    OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (f_mode2 binds.a_args) binds.Ψ)
  Post γt rv := iprop(
    ∃ res, ∃ retCur : CallBindCursor T GF Eff pc, ∃ wirePreds : IndexedDagWirePreds T GF Eff pc hvalid.ctx,
      binds.Ψ res ∗
      NaPool γt (↑unsyncN) ∗
      IndexedOwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
        binds retCur wirePreds γt res rv)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem indexedBackTupleSpecAux_ofUniform_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (w : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
      IndexedBackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur
          (IndexedDagWirePreds.ofUniform w) γt regs backs =
        BackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur w γt regs backs
  | [], _ => by
    conv => lhs; rw [IndexedBackTupleSpecAux.eq_def]
    conv => rhs; rw [BackTupleSpecAux.eq_def]
  | [ρ], br => by
    conv => lhs; rw [IndexedBackTupleSpecAux.eq_def]
    conv => rhs; rw [BackTupleSpecAux.eq_def]
    dsimp only
    by_cases hni : info.sig.nestedInnerRegions.contains ρ
    · simp only [hni, ↓reduceDIte]; rfl
    · simp only [hni, Bool.false_eq_true]; rfl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl) => by
    conv => lhs; rw [IndexedBackTupleSpecAux.eq_def]
    conv => rhs; rw [BackTupleSpecAux.eq_def]
    dsimp only
    rw [indexedBackTupleSpecAux_ofUniform_eq env ctx bridge MSpecs TermPost binds retCur w γt [ρ₁] br₁,
        indexedBackTupleSpecAux_ofUniform_eq env ctx bridge MSpecs TermPost binds retCur w γt (ρ₂ :: rest) tl]
termination_by regs _ => regs.length

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem indexedOwnCallRetAndBacks_ofUniform_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (w : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (res : _) (rv : MrValue) :
    IndexedOwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur
        (IndexedDagWirePreds.ofUniform w) γt res rv =
      OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur w γt res rv := by
  have heq_aux :
      IndexedBackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur
          (IndexedDagWirePreds.ofUniform w) γt info.outlivesDagOrder =
        BackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur w γt info.outlivesDagOrder :=
    funext fun backs => indexedBackTupleSpecAux_ofUniform_eq env ctx bridge MSpecs TermPost binds retCur w γt
      info.outlivesDagOrder backs
  unfold IndexedOwnCallRetAndBacks OwnCallRetAndBacks BackTupleSpec
  rw [heq_aux]; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem indexedOwnCallRetAndBacks_true {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : IndexedDagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (a_ret : ctx.carrier info.sig.output)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (rv : MrValue) (hmut : info.sig.hasNonStaticMutSignature = true) :
    IndexedOwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
        (cast (by simp [hmut]) (a_ret, backs)) rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        IndexedBackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur wirePreds γt info.outlivesDagOrder backs ∗
        ShrReturnWands binds retCur γt) := by
  unfold IndexedOwnCallRetAndBacks
  split
  · next ht => dsimp only; rw [cast_cast, cast_eq]
  · next hf => rw [hmut] at hf; cases hf

/-- Collapse lemma `[B3a]`: once `OwnStateSpecs.DagWirePreds` carries the `k : Nat` slot index
    directly (making uniform embedding trivial), `IndexedDagWirePreds` collapses into
    `OwnStateSpecs.aeneasMode2FnSpec`. -/
theorem memSwapMutRefMode2FnSpec_of_uniform
    {krate : Crate} {fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (numTraitClauses : Nat := 0)
    (callerOutlives : List (RegionVar × RegionVar) := [])
    (f_mode2 :
      let info := mode2SigInfo sig_poly gs numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo sig_poly gs numTraitClauses callerOutlives))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (huniform : ∀ (γt : LLBCThreadId) (res : _) (retCur : CallBindCursor T GF Eff pc)
        (iw : IndexedDagWirePreds T GF Eff pc hvalid.ctx) (rv : MrValue),
      IndexedOwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
        binds retCur iw γt res rv ⊢@{IProp GF}
        ∃ w : DagWirePreds T GF Eff pc hvalid.ctx,
          OwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
            binds retCur w γt res rv) :
    ∀ func,
      lfn_wp pc TermPost func
        (memSwapMutRefMode2FnSpec MSpecs TermPost hvalid sig_poly gs numTraitClauses callerOutlives f_mode2 binds opaqueSpec) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasMode2FnSpec MSpecs TermPost hvalid sig_poly gs numTraitClauses callerOutlives f_mode2 binds opaqueSpec) := by
  intro func
  dsimp only [memSwapMutRefMode2FnSpec, aeneasMode2FnSpec, aeneasSigFnSpec]
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %arg_vals %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %arg_vals %callee_ret_ty
    [] [Hpre Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; · iexact Hpre
    iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    icases Hpost with ⟨%res, %retCur, %iw, Hψ, Hpool_u, Hret_post⟩
    icases huniform γt res retCur iw rv $$ Hret_post with ⟨%w, Hret'⟩
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u Hret' Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']; · iexists res, retCur, w; iframe Hψ Hpool_u Hret'
      iexact Hpool'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem indexedBackTupleSpecAux_triple_01_2 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : IndexedDagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) {ρ₀ ρ₁ ρ₂ : RegionVar} (regs : List RegionVar) (hdag : regs = [ρ₀, ρ₁, ρ₂])
    (hni0 : info.sig.nestedInnerRegions.contains ρ₀ = false)
    (hni1 : info.sig.nestedInnerRegions.contains ρ₁ = false)
    (hni2 : info.sig.nestedInnerRegions.contains ρ₂ = true)
    (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))) :
    let p :
        BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) ctx.adtMap ×
        BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) ctx.adtMap ×
        (BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) ctx.adtMap ×
         BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) ctx.adtMap) :=
      cast (by
        rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
        simp only [hni0, hni1, hni2, Bool.false_eq_true, ↓reduceIte]) backs
    IndexedBackTupleSpecAux env ctx bridge MSpecs TermPost binds retCur wirePreds γt regs backs =
      iprop(IndexedMainBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ₀ p.1 ∗
        IndexedMainBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ₁ p.2.1 ∗
        IndexedPipeBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ₂ p.2.2.1 ∗
        IndexedMainBackClosureSpec env ctx bridge MSpecs TermPost binds retCur wirePreds γt ρ₂ p.2.2.2) := by
  subst hdag
  rcases backs with ⟨b₀, b₁, b₂⟩
  rw [IndexedBackTupleSpecAux.eq_def]; dsimp only
  rw [IndexedBackTupleSpecAux.eq_def, IndexedBackTupleSpecAux.eq_def]; dsimp only
  rw [IndexedBackTupleSpecAux.eq_def, IndexedBackTupleSpecAux.eq_def]; dsimp only
  simp only [hni0, hni1, hni2, Bool.false_eq_true]
  have hcp : ∀ {A₁ A₂ B₁ B₂ : Type} (hP : (A₁ × B₁) = (A₂ × B₂)) (hA : A₁ = A₂) (hB : B₁ = B₂)
      (a : A₁) (b : B₁), cast hP (a, b) = (cast hA a, cast hB b) := fun _ hA hB _ _ => by
    subst hA; subst hB; rfl
  rw [hcp _
    (by dsimp only [BackRegionClosure]; simp only [hni0, Bool.false_eq_true, ↓reduceIte])
    (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni1, hni2, Bool.false_eq_true, ↓reduceIte])]
  rw [hcp _
    (by dsimp only [BackRegionClosure]; simp only [hni1, Bool.false_eq_true, ↓reduceIte])
    (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni2, ↓reduceIte])]
  rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_cast_id2_app_1 {A_in0 A_out0 A_in1 A_out1 B_id F_back : Type}
    (h1 : ((B_id → _root_.ITree.ITree (termE ⊕ₑ Eff) B_id) ×
           (B_id → _root_.ITree.ITree (termE ⊕ₑ Eff) B_id)) = F_back)
    (h2 : F_back =
      ((A_in0 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out0) ×
       (A_in1 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out1)))
    (hIn0 : B_id = A_in0) (hOut0 : B_id = A_out0)
    (hIn1 : B_id = A_in1) (hOut1 : B_id = A_out1)
    (a : A_in0) :
    (cast h2 (cast h1 (fun (x : B_id) => (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) B_id),
                       fun (x : B_id) => (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) B_id)))).1 a =
      Pure.pure (cast hOut0 (cast hIn0.symm a)) := by
  subst hIn0; subst hOut0; subst hIn1; subst hOut1; rw [cast_cast]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_cast_id2_app_2 {A_in0 A_out0 A_in1 A_out1 B_id F_back : Type}
    (h1 : ((B_id → _root_.ITree.ITree (termE ⊕ₑ Eff) B_id) ×
           (B_id → _root_.ITree.ITree (termE ⊕ₑ Eff) B_id)) = F_back)
    (h2 : F_back =
      ((A_in0 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out0) ×
       (A_in1 → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out1)))
    (hIn0 : B_id = A_in0) (hOut0 : B_id = A_out0)
    (hIn1 : B_id = A_in1) (hOut1 : B_id = A_out1)
    (a : A_in1) :
    (cast h2 (cast h1 (fun (x : B_id) => (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) B_id),
                       fun (x : B_id) => (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) B_id)))).2 a =
      Pure.pure (cast hOut1 (cast hIn1.symm a)) := by
  subst hIn0; subst hOut0; subst hIn1; subst hOut1; rw [cast_cast]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_unpackRightProd_pair_cast {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {ms : List SymTy} {τ τ' : SymTy} (h : ms = [τ, τ])
    (hc : ctx.carrier τ' = ctx.carrier τ)
    (hP : (ctx.carrier τ' × ctx.carrier τ') = rightProdType (ms.map ctx.carrier))
    (x : ctx.carrier τ' × ctx.carrier τ') :
    unpackRightProd ctx ms (cast hP x) = [⟨τ, cast hc x.1⟩, ⟨τ, cast hc x.2⟩] := by
  have hcast_prod : ∀ {A₁ B₁ A₂ B₂ : Type} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (hP : (A₁ × B₁) = (A₂ × B₂)) (y : A₁ × B₁), cast hP y = (cast hA y.1, cast hB y.2) :=
    fun hA hB _ _ => by cases hA; cases hB; rfl
  subst h
  dsimp only [List.map, rightProdType, unpackRightProd]
  rw [hcast_prod hc hc hP x]

/-- Mode-2 Layer-1 `ITree` model for `core::mem::swap<&'2 mut U>(&'0 mut &'2 mut U, &'1 mut &'2 mut U)` (`Mut`). -/
noncomputable def memSwapMutRefITree {krate : Crate} (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true) :
    ∀ (tyCarriers : Fin fd_inst.generics.numTypes → Type)
      (constVals : Fin fd_inst.generics.numConsts → Int)
      (layouts : Fin fd_inst.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd_inst tyCarriers constVals layouts),
      let info := mode2SigInfo memSwapPolySig gs fd_poly.generics.numTraitClauses callerOutlives
      rightProdType (info.sig.inputs.map (evalHiCarrier krate fd_inst tyCarriers constVals dicts · adtMap 64)) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64 ×
          BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts info adtMap
        else evalHiCarrier krate fd_inst tyCarriers constVals dicts info.sig.output adtMap 64) :=
  fun tyCarriers constVals layouts dicts a_args =>
    let ntc := fd_poly.generics.numTraitClauses
    let sig_m := memSwapMode2_sig_eq gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
      hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
    let sl_m := memSwapMode2_slot_lists gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
      hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
    let hin' := sig_m.1
    let hout' := sig_m.2.1
    let hmut' := sig_m.2.2.2.2.2.1
    let hni' := sig_m.2.2.2.2.2.2.1
    let hdag' := sig_m.2.2.2.2.2.2.2.2.1
    let hpi2 := sl_m.2.1
    let hpo2 := sl_m.2.2.1
    let hmi2 := sl_m.2.2.2.1
    let hmo2 := sl_m.2.2.2.2.1
    let hmi0 := sl_m.2.2.2.2.2.1
    let hmo0 := sl_m.2.2.2.2.2.2.1
    let hmi1 := sl_m.2.2.2.2.2.2.2.1
    let hmo1 := sl_m.2.2.2.2.2.2.2.2
    let pair : evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64 ×
        evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64 :=
      cast (by
        dsimp only [mode2SigInfo]
        rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
            Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hin']
        dsimp only [List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
            mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt]) a_args
    let bk0 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₀ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hno0 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₀ = false := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp; exact hdiff₀₂
        rw [hno0]; simp only [Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi0, hmo0]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        (fun (_ : Unit) => (pure pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) _))
    let bk1 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₁ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hno1 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₁ = false := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp; exact hdiff₁₂
        rw [hno1]; simp only [Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi1, hmo1]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        (fun (_ : Unit) => (pure pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) _))
    let A_u := evalHiCarrier krate fd_inst tyCarriers constVals dicts innerU adtMap 64
    let bk2 : BackRegionClosure Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) ρ₂ adtMap :=
      cast (by
        dsimp only [BackRegionClosure]
        have hyes2 : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.nestedInnerRegions.contains ρ₂ = true := by
          dsimp only [mode2SigInfo]
          rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
              Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hni']
          simp
        rw [hyes2]; simp only [↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]
        dsimp only [List.map, rightProdType]
        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst tyCarriers constVals layouts dicts adtMap innerU])
        ((fun (p : A_u × A_u) => (pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
         (fun (p : A_u × A_u) => (pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))))
    let bk_all : BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives) adtMap :=
      cast (by
        dsimp only [BackClosureTuple]
        have hd_eq : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).outlivesDagOrder = [ρ₀, ρ₁, ρ₂] := hdag'
        rw [hd_eq]; rfl) (bk0, bk1, bk2)
    let u_out : evalHiCarrier krate fd_inst tyCarriers constVals dicts
        (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.output adtMap 64 :=
      cast (by
        dsimp only [mode2SigInfo]
        rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
            Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl, hout']
        exact (mem_evalHiCarrier_unit_adt tyCarriers constVals dicts adtMap).symm) ()
    cast (by
      have hm : (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.hasNonStaticMutSignature = true := hmut'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm)])
      (pure (u_out, bk_all) : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (evalHiCarrier krate fd_inst tyCarriers constVals dicts
          (mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.output adtMap 64 ×
         BackClosureTuple Eff krate fd_inst tyCarriers constVals dicts
          (mode2SigInfo memSwapPolySig gs ntc callerOutlives) adtMap))

/-- Mode-2 bridge lifting `memSwapLFnSpec` into `memSwapMutRefMode2FnSpec` (`IndexedDagWirePreds`)
    for `core::mem::swap<&'2 mut U>` (`Mut`). -/
theorem memSwap_mutRef_mode2FnSpec_of_core
    {krate : Crate} {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd_inst adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy) (H_U : HiTyRel T GF Eff pc)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (hres_U : hvalid.env.resolve? innerU = some H_U)
    (hsized_U : H_U.semInterp.resolvedTy.pointee.layout.isSized = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo memSwapPolySig gs fd_poly.generics.numTraitClauses callerOutlives))
    (hb_ok : ∀ b ∈ binds.mutBinds ρ₀ ++ binds.mutBinds ρ₁,
      hvalid.env.resolve? b.innerTy = none ∧
      (PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds T b.place (Target.ptrSize T)))
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
        (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
        (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (memSwapMutRefMode2FnSpec MSpecs TermPost hvalid memSwapPolySig gs fd_poly.generics.numTraitClauses
          callerOutlives
          (fun a_args =>
            cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
              (memSwapMutRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) a_args)))
          binds opaqueSpec) := by
  let ntc := fd_poly.generics.numTraitClauses
  let info := mode2SigInfo memSwapPolySig gs ntc callerOutlives
  have sig_m := memSwapMode2_sig_eq gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
    hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
  have sl_m := memSwapMode2_slot_lists gs ntc callerOutlives ρ₀ ρ₁ ρ₂ .Mut innerU hreg_nr hty_nt
    hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
  have hsig_in : info.sig.inputs = [.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut, .ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut] := sig_m.1
  have hsig_out : info.sig.output = .unit := sig_m.2.1
  have hact_eq : info.sig.activeRegions = [ρ₀, ρ₁, ρ₂] := sig_m.2.2.2.1
  have hmut_true : info.sig.hasNonStaticMutSignature = true := sig_m.2.2.2.2.2.1
  have hni_eq : info.sig.nestedInnerRegions = [ρ₂] := sig_m.2.2.2.2.2.2.1
  have hdag_eq : info.outlivesDagOrder = [ρ₀, ρ₁, ρ₂] := sig_m.2.2.2.2.2.2.2.2.1
  have hno_ni0 : info.sig.nestedInnerRegions.contains ρ₀ = false := by rw [hni_eq]; simp; exact hdiff₀₂
  have hno_ni1 : info.sig.nestedInnerRegions.contains ρ₁ = false := by rw [hni_eq]; simp; exact hdiff₁₂
  have hyes_ni2 : info.sig.nestedInnerRegions.contains ρ₂ = true := by rw [hni_eq]; simp
  have hpi2 : pipeInSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.1
  have hpo2 : pipeOutSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.2.1
  have hmi2 : mainInSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.2.2.1
  have hmo2 : mainOutSlotTysAt info ρ₂ = [innerU.eraseSlotTy, innerU.eraseSlotTy] := sl_m.2.2.2.2.1
  have hmi0 : mainInSlotTysAt info ρ₀ = [] := sl_m.2.2.2.2.2.1
  have hmo0 : mainOutSlotTysAt info ρ₀ = [innerU.eraseSlotTy] := sl_m.2.2.2.2.2.2.1
  have hmi1 : mainInSlotTysAt info ρ₁ = [] := sl_m.2.2.2.2.2.2.2.1
  have hmo1 : mainOutSlotTysAt info ρ₁ = [innerU.eraseSlotTy] := sl_m.2.2.2.2.2.2.2.2
  iintro Hcore
  unfold memSwapMutRefMode2FnSpec lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %arg_vals %callee_ret_ty %hp
    ⟨⟨Hargs_own, Hpool_u, Hwp⟩, Hpool⟩ Hret Hargs_fr Hdst Hcont
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt arg_vals
      (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut) hsig_in) $$ Hargs_own with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, H0, H1⟩
  subst hargs_eq
  have hbor_ref : (SymTy.ref ρ₂ innerU .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  cases hpop0 : popCallMutBind false binds.toCursor ρ₀ with
  | mk obx cur1 =>
    cases obx with
    | none =>
      icases (mem_ownCallValCore_ref_mut_nested_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt ρ₀ (.ref ρ₂ innerU .Mut) _ mv0 ty0 binds.toCursor cur1 hne₀ hpop0) $$ H0 with %hf
      exact False.elim hf
    | some b_x =>
      icases (mem_ownCallValCore_ref_mut_nested hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt ρ₀ (.ref ρ₂ innerU .Mut) _ mv0 ty0 binds.toCursor cur1 b_x hne₀ hbor_ref hpop0) $$ H0 with
        ⟨%ty_in0, %pt0, %mv_in0, %⟨hmv0_eq, hty0_eq, hlay_in_x, hal_x⟩, Haddr_x, Hpts_x, #Hinb_x, Hinner0⟩
      have hpop_step0 : (popCallValBinds false (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) binds.toCursor).2 =
          (popCallValBinds true (.ref ρ₂ innerU .Mut) cur1).2 := by
        rw [mem_popCallValBinds_ref_mut_nested binds.toCursor hne₀ hbor_ref hpop0]
      cases hpop0_2 : popCallMutBind true cur1 ρ₂ with
      | mk obx2 cur1_2 =>
        cases obx2 with
        | none =>
          icases (mem_ownCallValCore_ref_mut_underMut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt ρ₂ innerU _ mv_in0 ty_in0 cur1 cur1_2 hne₂ hpop0_2) $$ Hinner0 with %hf
          exact False.elim hf
        | some b_x2 =>
          icases (mem_ownCallValCore_ref_mut_underMut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
              γt ρ₂ innerU _ mv_in0 ty_in0 cur1 cur1_2 b_x2 hne₂ hbU hpop0_2 hres_U) $$ Hinner0 with
            ⟨%v_x2, %a_hi_x2, %⟨hmv_in0, hty_in0_eq, hal_x2, hb_x2_er, hb_x2_H, hrel_x2⟩,
              Haddr_x2, Hown_x2, #Hinb_x2⟩
          have hpop0_2_eq : (popCallValBinds false (.ref ρ₀ (.ref ρ₂ innerU .Mut) .Mut) binds.toCursor).2 = cur1_2 := by
            rw [hpop_step0, mem_popCallValBinds_ref_mut_borrowFree cur1 hne₂ hbU, hpop0_2]
          irevert H1; rw [hpop0_2_eq]; iintro H1
          cases hpop1 : popCallMutBind false cur1_2 ρ₁ with
          | mk oby cur2 =>
            cases oby with
            | none =>
              icases (mem_ownCallValCore_ref_mut_nested_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt ρ₁ (.ref ρ₂ innerU .Mut) _ mv1 ty1 cur1_2 cur2 hne₁ hpop1) $$ H1 with %hf
              exact False.elim hf
            | some b_y =>
              icases (mem_ownCallValCore_ref_mut_nested hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt ρ₁ (.ref ρ₂ innerU .Mut) _ mv1 ty1 cur1_2 cur2 b_y hne₁ hbor_ref hpop1) $$ H1 with
                ⟨%ty_in1, %pt1, %mv_in1, %⟨hmv1_eq, hty1_eq, hlay_in_y, hal_y⟩, Haddr_y, Hpts_y, #Hinb_y, Hinner1⟩
              cases hpop1_2 : popCallMutBind true cur2 ρ₂ with
              | mk oby2 cur_end =>
                cases oby2 with
                | none =>
                  icases (mem_ownCallValCore_ref_mut_underMut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                      γt ρ₂ innerU _ mv_in1 ty_in1 cur2 cur_end hne₂ hpop1_2) $$ Hinner1 with %hf
                  exact False.elim hf
                | some b_y2 =>
                  icases (mem_ownCallValCore_ref_mut_underMut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                      γt ρ₂ innerU _ mv_in1 ty_in1 cur2 cur_end b_y2 hne₂ hbU hpop1_2 hres_U) $$ Hinner1 with
                    ⟨%v_y2, %a_hi_y2, %⟨hmv_in1, hty_in1_eq, hal_y2, hb_y2_er, hb_y2_H, hrel_y2⟩,
                      Haddr_y2, Hown_y2, #Hinb_y2⟩
                  have hpop1_2_eq : (popCallValBinds false (.ref ρ₁ (.ref ρ₂ innerU .Mut) .Mut) cur1_2).2 = cur_end := by
                    rw [mem_popCallValBinds_ref_mut_nested cur1_2 hne₁ hbor_ref hpop1,
                      mem_popCallValBinds_ref_mut_borrowFree cur2 hne₂ hbU, hpop1_2]
                  have hrem' : ∀ r, cur_end.mutBinds r = [] ∧ cur_end.nestedMutBinds r = [] ∧ cur_end.shrBinds r = [] := by
                    have h := hpop_ok.2.2; rw [hpop0_2_eq, hpop1_2_eq] at h; exact h
                  have hmut0_eq : binds.mutBinds ρ₀ = [b_x] := by
                    have h1 : cur1_2.mutBinds ρ₀ = cur1.mutBinds ρ₀ := by
                      unfold popCallMutBind at hpop0_2; cases hn : cur1.nestedMutBinds ρ₂ <;> rw [hn] at hpop0_2 <;> cases hpop0_2; rfl
                    have h2 : cur2.mutBinds ρ₀ = cur1_2.mutBinds ρ₀ := by
                      unfold popCallMutBind at hpop1; cases hm : cur1_2.mutBinds ρ₁ <;> rw [hm] at hpop1 <;> cases hpop1; simp [beq_false_of_ne hdiff₀₁]
                    have h3 : cur_end.mutBinds ρ₀ = cur2.mutBinds ρ₀ := by
                      unfold popCallMutBind at hpop1_2; cases hn : cur2.nestedMutBinds ρ₂ <;> rw [hn] at hpop1_2 <;> cases hpop1_2; rfl
                    unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                    cases hm0 : binds.mutBinds ρ₀ <;> rw [hm0] at hpop0 <;> cases hpop0
                    have h0' := (hrem' ρ₀).1; rw [h3, h2, h1] at h0'; simp only [beq_self_eq_true, ↓reduceIte] at h0'; subst h0'; rfl
                  have hmut1_eq : binds.mutBinds ρ₁ = [b_y] := by
                    have ha : cur1.mutBinds ρ₁ = binds.mutBinds ρ₁ := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases hm0 : binds.mutBinds ρ₀ <;> rw [hm0] at hpop0 <;> cases hpop0; simp [beq_false_of_ne hdiff₀₁.symm]
                    have hb : cur1_2.mutBinds ρ₁ = cur1.mutBinds ρ₁ := by
                      unfold popCallMutBind at hpop0_2; cases hn : cur1.nestedMutBinds ρ₂ <;> rw [hn] at hpop0_2 <;> cases hpop0_2; rfl
                    have hd : cur_end.mutBinds ρ₁ = cur2.mutBinds ρ₁ := by
                      unfold popCallMutBind at hpop1_2; cases hn : cur2.nestedMutBinds ρ₂ <;> rw [hn] at hpop1_2 <;> cases hpop1_2; rfl
                    unfold popCallMutBind at hpop1
                    cases hm1 : cur1_2.mutBinds ρ₁ <;> rw [hm1] at hpop1 <;> cases hpop1
                    have h1' := (hrem' ρ₁).1; rw [hd] at h1'; simp only [beq_self_eq_true, ↓reduceIte] at h1'; subst h1'; rw [← ha, ← hb, hm1]
                  have hmut2_eq : binds.mutBinds ρ₂ = [] := by
                    have ha : cur1.mutBinds ρ₂ = binds.mutBinds ρ₂ := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases hm0 : binds.mutBinds ρ₀ <;> rw [hm0] at hpop0 <;> cases hpop0; simp [beq_false_of_ne hdiff₀₂.symm]
                    have hb : cur1_2.mutBinds ρ₂ = cur1.mutBinds ρ₂ := by
                      unfold popCallMutBind at hpop0_2; cases hn : cur1.nestedMutBinds ρ₂ <;> rw [hn] at hpop0_2 <;> cases hpop0_2; rfl
                    have hc : cur2.mutBinds ρ₂ = cur1_2.mutBinds ρ₂ := by
                      unfold popCallMutBind at hpop1; cases hm1 : cur1_2.mutBinds ρ₁ <;> rw [hm1] at hpop1 <;> cases hpop1; simp [beq_false_of_ne hdiff₁₂.symm]
                    have hd : cur_end.mutBinds ρ₂ = cur2.mutBinds ρ₂ := by
                      unfold popCallMutBind at hpop1_2; cases hn : cur2.nestedMutBinds ρ₂ <;> rw [hn] at hpop1_2 <;> cases hpop1_2; rfl
                    have hr2 := (hrem' ρ₂).1; rwa [hd, hc, hb, ha] at hr2
                  have hnest_nil : ∀ r, r = ρ₀ ∨ r = ρ₁ → binds.nestedMutBinds r = [] := fun r hr => by
                    have hne_r2 : r ≠ ρ₂ := hr.elim (fun h => h ▸ hdiff₀₂) (fun h => h ▸ hdiff₁₂)
                    have ha : cur1.nestedMutBinds r = binds.nestedMutBinds r := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases h0 : binds.mutBinds ρ₀ <;> rw [h0] at hpop0 <;> cases hpop0; rfl
                    have hb : cur1_2.nestedMutBinds r = cur1.nestedMutBinds r := by
                      unfold popCallMutBind at hpop0_2; cases hs : cur1.nestedMutBinds ρ₂ <;> rw [hs] at hpop0_2 <;> cases hpop0_2; simp [beq_false_of_ne hne_r2]
                    have hc : cur2.nestedMutBinds r = cur1_2.nestedMutBinds r := by
                      unfold popCallMutBind at hpop1; cases hm1 : cur1_2.mutBinds ρ₁ <;> rw [hm1] at hpop1 <;> cases hpop1; rfl
                    have hd : cur_end.nestedMutBinds r = cur2.nestedMutBinds r := by
                      unfold popCallMutBind at hpop1_2; cases hs : cur2.nestedMutBinds ρ₂ <;> rw [hs] at hpop1_2 <;> cases hpop1_2; simp [beq_false_of_ne hne_r2]
                    have hr' := (hrem' r).2.1; rwa [hd, hc, hb, ha] at hr'
                  have hnest2_eq : binds.nestedMutBinds ρ₂ = [b_x2, b_y2] := by
                    have ha : cur1.nestedMutBinds ρ₂ = binds.nestedMutBinds ρ₂ := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases h0 : binds.mutBinds ρ₀ <;> rw [h0] at hpop0 <;> cases hpop0; rfl
                    have hc : cur2.nestedMutBinds ρ₂ = cur1_2.nestedMutBinds ρ₂ := by
                      unfold popCallMutBind at hpop1; cases hm1 : cur1_2.mutBinds ρ₁ <;> rw [hm1] at hpop1 <;> cases hpop1; rfl
                    unfold popCallMutBind at hpop0_2
                    cases hs0 : cur1.nestedMutBinds ρ₂ with
                    | nil => rw [hs0] at hpop0_2; cases hpop0_2
                    | cons bx2' tl0 =>
                      rw [hs0] at hpop0_2; dsimp only at hpop0_2; injection hpop0_2 with hbx2' hc12
                      unfold popCallMutBind at hpop1_2
                      cases hs1 : cur2.nestedMutBinds ρ₂ with
                      | nil => rw [hs1] at hpop1_2; cases hpop1_2
                      | cons by2' tl1 =>
                        rw [hs1] at hpop1_2; dsimp only at hpop1_2; injection hpop1_2 with hby2' hce
                        have h2' := (hrem' ρ₂).2.1; rw [← hce] at h2'; simp only [beq_self_eq_true, ↓reduceIte] at h2'
                        rw [hc, ← hc12] at hs1; simp only [beq_self_eq_true, ↓reduceIte] at hs1
                        cases hbx2'; cases hby2'; subst h2'; rw [← ha, hs0, hs1]
                  have hshr_nil : ∀ r, binds.shrBinds r = [] := fun r => by
                    have ha : cur1.shrBinds r = binds.shrBinds r := by
                      unfold popCallMutBind AeneasCallBinds.toCursor at hpop0; dsimp only at hpop0
                      cases h0 : binds.mutBinds ρ₀ <;> rw [h0] at hpop0 <;> cases hpop0; rfl
                    have hb : cur1_2.shrBinds r = cur1.shrBinds r := by
                      unfold popCallMutBind at hpop0_2; cases hs : cur1.nestedMutBinds ρ₂ <;> rw [hs] at hpop0_2 <;> cases hpop0_2; rfl
                    have hc : cur2.shrBinds r = cur1_2.shrBinds r := by
                      unfold popCallMutBind at hpop1; cases hm1 : cur1_2.mutBinds ρ₁ <;> rw [hm1] at hpop1 <;> cases hpop1; rfl
                    have hd : cur_end.shrBinds r = cur2.shrBinds r := by
                      unfold popCallMutBind at hpop1_2; cases hs : cur2.nestedMutBinds ρ₂ <;> rw [hs] at hpop1_2 <;> cases hpop1_2; rfl
                    have hr' := (hrem' r).2.2; rwa [hd, hc, hb, ha] at hr'
                  obtain ⟨sz_U, al_U, hlay_U_pt, hpt_U, _⟩ := hiTyRel_sized_layout H_U hsized_U
                  have hpwf_U : H_U.semInterp.resolvedTy.pointee.checkWf T pc.env.prog = .ok () :=
                    H_U.semInterp.tyWf.pointee_wf
                  have hmk_U : H_U.semInterp.resolvedTy.pointee.layout.metaKind = .None := by rw [hpt_U]; rfl
                  have hlay_ptr0 : pt0.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) := by
                    have hl : (Ty.Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee)).layout? T =
                        some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
                      simp [Ty.layout?, PtrType.metaKind, hmk_U]
                    rw [hty_in0_eq, hl] at hlay_in_x; injection hlay_in_x with h1; exact h1.symm
                  have hlay_ptr1 : pt1.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) := by
                    have hl : (Ty.Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee)).layout? T =
                        some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
                      simp [Ty.layout?, PtrType.metaKind, hmk_U]
                    rw [hty_in1_eq, hl] at hlay_in_y; injection hlay_in_y with h1; exact h1.symm
                  obtain ⟨hres_bx, h_inb_bx⟩ := hb_ok b_x (by simp [hmut0_eq])
                  obtain ⟨hres_by, h_inb_by⟩ := hb_ok b_y (by simp [hmut1_eq])
                  icases h_inb_bx $$ Hinb_x with #Hinb_x_sz
                  icases h_inb_by $$ Hinb_y with #Hinb_y_sz
                  irevert Hinb_x2; rw [placeInboundsFor_sized_eq hsized_U]; iintro #Hinb_x2_sz
                  irevert Hinb_y2; rw [placeInboundsFor_sized_eq hsized_U]; iintro #Hinb_y2_sz
                  icases (elemOwnHiPlace_ptr_inbounds_acc H_U hsized_U γt b_x2.place a_hi_x2 v_x2) $$
                    [Hown_x2 Hinb_x2_sz] with ⟨%dq_x2, Hal_x2, Hclose_x2⟩
                  · iframe Hown_x2 Hinb_x2_sz
                  icases (elemOwnHiPlace_ptr_inbounds_acc H_U hsized_U γt b_y2.place a_hi_y2 v_y2) $$
                    [Hown_y2 Hinb_y2_sz] with ⟨%dq_y2, Hal_y2, Hclose_y2⟩
                  · iframe Hown_y2 Hinb_y2_sz
                  have hsz_U_eq : sliceElemSz H_U hsized_U = sz_U := by
                    have h := sliceElem_layout H_U hsized_U; rw [hlay_U_pt] at h; cases h; rfl
                  irevert Hal_x2 Hclose_x2 Hal_y2 Hclose_y2; rw [hsz_U_eq]
                  iintro Hal_x2 Hclose_x2 Hal_y2 Hclose_y2
                  let a_in_pair : hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU :=
                    cast (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]) binds.a_args
                  have hc_adt_in :
                      rightProdType ((mode2SigInfo memSwapPolySig gs ntc callerOutlives).sig.inputs.map
                        (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · adtMap 64)) =
                      (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64 ×
                       evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64) := by
                    dsimp only [mode2SigInfo]
                    rw [show (inferSigSlots (Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives)).sig =
                        Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives from rfl,
                      show Gen.substGSymFunSig memSwapPolySig gs ntc callerOutlives = info.sig from rfl, hsig_in]
                    dsimp only [List.map, rightProdType]
                    rw [mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt,
                        mem_evalHiCarrier_ref_adt, mem_evalHiCarrier_ref_adt]
                  have h_adt_er : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                      innerU.eraseSlotTy hvalid.ctx.adtMap 64 = hvalid.ctx.carrier innerU :=
                    evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.layouts hvalid.ctx.dicts hvalid.ctx.adtMap innerU
                  have hbk_type :
                      ((Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) ×
                       (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU)) ×
                       (((hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU) →
                          _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU)) ×
                        ((hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU) →
                          _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.carrier innerU × hvalid.ctx.carrier innerU)))) =
                      BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
                    dsimp only [BackClosureTuple]
                    rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                    simp only [hno_ni0, hno_ni1, hyes_ni2, Bool.false_eq_true, ↓reduceIte, BackSlotClosure,
                      hmi0, hmo0, hmi1, hmo1, hpi2, hpo2, hmi2, hmo2]
                    dsimp only [List.map, rightProdType]
                    rw [h_adt_er]
                  let A_u := hvalid.ctx.carrier innerU
                  let bk_raw : BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                      hvalid.ctx.dicts info hvalid.ctx.adtMap :=
                    cast hbk_type
                      ((fun (_ : Unit) => (pure a_in_pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                       (fun (_ : Unit) => (pure a_in_pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                       ((fun (p : A_u × A_u) => (pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
                        (fun (p : A_u × A_u) => (pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)))))
                  let res_val :
                      (if info.sig.hasNonStaticMutSignature then
                        hvalid.ctx.carrier info.sig.output ×
                        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
                      else hvalid.ctx.carrier info.sig.output) :=
                    cast (by simp [hmut_true])
                      ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw)
                  have hit_eq :
                      (cast (mem_mode2_itree_eq hvalid hadt memSwapPolySig gs callerOutlives)
                        (memSwapMutRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
                          hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
                          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                          (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args))) =
                        pure res_val := by
                    unfold memSwapMutRefITree
                    dsimp only
                    rw [cast_cast]
                    have hc_pair := mem_cast_prod_compat
                      (B := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64)
                      (C := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64)
                      (D := A_u) (E := A_u)
                      hc_adt_in
                      ((mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives).symm.trans
                        (by rw [hsig_in]; simp [rightProdType, PolyTyCtx.carrier_ref]; rfl))
                      (by dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt])
                      (by dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt])
                      (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)
                    have h_out_eq : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                        info.sig.output adtMap 64 = hvalid.ctx.carrier info.sig.output := by
                      unfold PolyTyCtx.carrier; rw [hadt]
                    have h_bk_adt_eq : BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                        hvalid.ctx.dicts info adtMap =
                        BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                          hvalid.ctx.dicts info hvalid.ctx.adtMap := by
                      rw [hadt]
                    have h_it_ret_eq :
                        (hvalid.ctx.carrier info.sig.output ×
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                            hvalid.ctx.dicts info hvalid.ctx.adtMap) =
                        (if info.sig.hasNonStaticMutSignature then
                          hvalid.ctx.carrier info.sig.output ×
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals
                            hvalid.ctx.dicts info hvalid.ctx.adtMap
                        else hvalid.ctx.carrier info.sig.output) := by
                      simp [hmut_true]
                    refine mem_cast_itree_pair_eq _ h_out_eq h_bk_adt_eq h_it_ret_eq _ _ _ _ ?_ ?_
                    · have h_u_eq : evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                          info.sig.output adtMap 64 = Unit := by
                        rw [hsig_out]
                        exact mem_evalHiCarrier_unit_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap
                      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                    · dsimp only [bk_raw]
                      have h_inner_eq : (evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64) =
                          A_u := by dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have h_tup_t :
                          (BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₀ adtMap ×
                           BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₁ adtMap ×
                           BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap) =
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info adtMap := by
                        dsimp only [BackClosureTuple]; rw [hdag_eq]; rfl
                      have h_b0_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₀ adtMap =
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) := by
                        dsimp only [BackRegionClosure]
                        simp only [hno_ni0, Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi0, hmo0]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have h_b1_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₁ adtMap =
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) := by
                        dsimp only [BackRegionClosure]
                        simp only [hno_ni1, Bool.false_eq_true, ↓reduceIte, BackSlotClosure, hmi1, hmo1]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have h_b2_t : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap =
                          (((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)) ×
                           ((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))) := by
                        dsimp only [BackRegionClosure]
                        simp only [hyes_ni2, ↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                        dsimp only [A_u]; unfold PolyTyCtx.carrier; rw [hadt]
                      have hc2_eq : cast h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).2 =
                          a_in_pair.2 :=
                        hc_pair.2.trans (by dsimp only [a_in_pair]; rw [cast_cast])
                      have hc1_eq : cast h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).1 =
                          a_in_pair.1 :=
                        hc_pair.1.trans (by dsimp only [a_in_pair]; rw [cast_cast])
                      let X0 := evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64 ×
                          evalHiCarrier krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts innerU adtMap 64
                      have h_b2_x0 : BackRegionClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info ρ₂ adtMap =
                          ((X0 → _root_.ITree.ITree (termE ⊕ₑ Eff) X0) ×
                           (X0 → _root_.ITree.ITree (termE ⊕ₑ Eff) X0)) := by
                        dsimp only [BackRegionClosure]
                        simp only [hyes_ni2, ↓reduceIte, BackSlotClosure, hpi2, hpo2, hmi2, hmo2]
                        dsimp only [List.map, rightProdType]
                        rw [evalHiCarrier_eraseSlotTy_eq krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts adtMap innerU]
                      have h_id2_heq :
                          HEq (cast h_b2_x0.symm
                            ((fun (p : X0) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) X0)),
                             (fun (p : X0) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) X0))))
                            ((fun (p : A_u × A_u) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
                             (fun (p : A_u × A_u) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)))) := by
                        have heq_f : ∀ {X Y : Type} (hXY : X = Y),
                            HEq ((fun (p : X) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) X)),
                                 (fun (p : X) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) X)))
                                ((fun (p : Y) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) Y)),
                                 (fun (p : Y) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) Y))) := by
                          intro X Y hXY; subst hXY; exact HEq.rfl
                        refine (cast_heq h_b2_x0.symm
                          ((fun (p : X0) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) X0)),
                           (fun (p : X0) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) X0)))).trans ?_
                        exact heq_f (show X0 = (A_u × A_u) by dsimp only [X0]; rw [h_inner_eq])
                      exact mem_cast_triple_eq_of_heq h_tup_t h_bk_adt_eq hbk_type h_b0_t h_b1_t h_b2_t
                        (mem_cast_bk1_heq _ h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).2
                          a_in_pair.2 hc2_eq)
                        (mem_cast_bk1_heq _ h_inner_eq
                          (cast hc_adt_in (cast (mem_mode2_param_eq hvalid hadt memSwapPolySig gs callerOutlives) binds.a_args)).1
                          a_in_pair.1 hc1_eq)
                        h_id2_heq
                  irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
                  iapply threadWP_fupd
                  imod Hwp with Hψ_it
                  imodintro
                  let Φ_p : MrValue → IProp GF := fun rv =>
                    iprop(∃ res, ∃ retCur : CallBindCursor T GF Eff pc, ∃ wirePreds : IndexedDagWirePreds T GF Eff pc hvalid.ctx,
                      binds.Ψ res ∗ NaPool γt (↑unsyncN) ∗
                      IndexedOwnCallRetAndBacks hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
                        binds retCur wirePreds γt res rv)
                  irevert Hpts_x Hpts_y Hargs_fr
                  rw [hmv0_eq, hty0_eq, hmv_in0, hty_in0_eq, hmv1_eq, hty1_eq, hmv_in1, hty_in1_eq]
                  iintro Hpts_x Hpts_y Hargs_fr
                  iapply (memSwapMode2_run_outer_core MSpecs TermPost func hargs_fn .Mutable
                    H_U.semInterp.resolvedTy.pointee hpt_U hpwf_U b_x b_y b_x2.place.ptr b_y2.place.ptr
                    pt0 pt1 hlay_ptr0 hlay_ptr1 hal_x hal_y dq_x2 dq_y2
                    γt F tid callers caller_fr nb ub caller_ret_ptr st up callee_fr ret_ptr arg_ptrs
                    callee_ret_ty hp (fun _ => binds.Ψ res_val) (pure ())
                    (by intro γt'; rw [wpWith_pure, mem_swap_itree, wpWith_pure])
                    Φ_p) $$ [Hcore] [Hclose_x2 Hclose_y2 Haddr_x Haddr_y Haddr_x2 Haddr_y2] Hpool Hpool_u [Hψ_it]
                    Hpts_x Hpts_y Hinb_x_sz Hinb_y_sz Hal_x2 Hal_y2 Hret Hargs_fr Hdst Hcont
                  · iintro %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ
                    unfold lfn_wp live_fn_wp
                    iapply Hcore $$ %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ
                  · iintro %rv ⟨%hrv, Hpool_u', Hpts_x', Hpts_y', Hal_x', Hal_y', Hψ_it⟩
                    ihave Hf_x2 := Hclose_x2 $$ Hal_x'
                    imod Hf_x2 with ⟨%v_x2', _⟩
                    ihave Hf_y2 := Hclose_y2 $$ Hal_y'
                    imod Hf_y2 with ⟨%v_y2', _⟩
                    imodintro
                    let wires : IndexedDagWirePreds T GF Eff pc hvalid.ctx :=
                      { mainInWire := fun ρ k τ a =>
                          if ρ == ρ₂ then
                            (if k == 0 then OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_x2 τ a
                             else if k == 1 then OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_y2 τ a
                             else iprop(emp))
                          else iprop(emp)
                        pipeOutWire := fun ρ k τ a =>
                          if ρ == ρ₂ then
                            (if k == 0 then OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_x2 τ a
                             else if k == 1 then OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_y2 τ a
                             else iprop(emp))
                          else iprop(emp) }
                    iexists res_val, ({} : CallBindCursor T GF Eff pc), wires
                    isplitl [Hψ_it]; · iexact Hψ_it
                    isplitl [Hpool_u']; · iexact Hpool_u'
                    have heq_p1 : res_val = cast (by simp [hmut_true])
                        ((cast (by rw [hsig_out, PolyTyCtx.carrier_unit]) () : hvalid.ctx.carrier info.sig.output), bk_raw) := rfl
                    rw [heq_p1, indexedOwnCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ _ _ _ hmut_true]
                    have hres_u : hvalid.env.resolve? .unit = some (unitHiTyRel pc) := by
                      dsimp only [HiTypeEnv.resolve?]; exact resolveSymHiTyRel?_unit hvalid.env
                    have hb_unit : (SymTy.unit).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]; rfl
                    isplitr
                    · iapply (mem_ownCallRet_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec {} γt _ rv
                        .unit hsig_out hb_unit hres_u (fun _ => ⟨rfl, rfl, rfl⟩) ()
                        ((hvalid.bridge.rel_unit hres_u _ ()).mpr trivial))
                      iapply (unitHiTyRel_hiOwnVal_iff pc γt () rv).mpr
                      ipureintro; exact hrv
                    isplitl [Haddr_x Hpts_x' Haddr_y Hpts_y']
                    · rw [indexedBackTupleSpecAux_triple_01_2 hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
                        binds {} wires γt info.outlivesDagOrder hdag_eq hno_ni0 hno_ni1 hyes_ni2 _]
                      have h_bk_tup :
                          BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap =
                          (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) hvalid.ctx.adtMap ×
                           BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) hvalid.ctx.adtMap ×
                           (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) hvalid.ctx.adtMap ×
                            BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) hvalid.ctx.adtMap)) := by
                        dsimp only [BackClosureTuple]
                        rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                        simp only [hno_ni0, hno_ni1, hyes_ni2, Bool.false_eq_true, ↓reduceIte]
                      have h_c0 :
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) =
                          BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                            (mainInSlotTysAt info ρ₀) (mainOutSlotTysAt info ρ₀) hvalid.ctx.adtMap := by
                        dsimp only [BackSlotClosure]; rw [hmi0, hmo0]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_c1 :
                          (Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) A_u) =
                          BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                            (mainInSlotTysAt info ρ₁) (mainOutSlotTysAt info ρ₁) hvalid.ctx.adtMap := by
                        dsimp only [BackSlotClosure]; rw [hmi1, hmo1]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_c2 :
                          (((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u)) ×
                           ((A_u × A_u) → _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))) =
                          (BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (pipeInSlotTysAt info ρ₂) (pipeOutSlotTysAt info ρ₂) hvalid.ctx.adtMap ×
                           BackSlotClosure Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
                              (mainInSlotTysAt info ρ₂) (mainOutSlotTysAt info ρ₂) hvalid.ctx.adtMap) := by
                        dsimp only [BackSlotClosure]; rw [hpi2, hpo2, hmi2, hmo2]; dsimp only [List.map, rightProdType]; rw [h_adt_er]
                      have h_bk_proj :
                          cast h_bk_tup bk_raw =
                            (cast h_c0 (fun (_ : Unit) => (_root_.Pure.pure a_in_pair.2 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                             cast h_c1 (fun (_ : Unit) => (_root_.Pure.pure a_in_pair.1 : _root_.ITree.ITree (termE ⊕ₑ Eff) A_u)),
                             cast h_c2 ((fun (p : A_u × A_u) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))),
                                        (fun (p : A_u × A_u) => (_root_.Pure.pure p : _root_.ITree.ITree (termE ⊕ₑ Eff) (A_u × A_u))))) := by
                        dsimp only [bk_raw]; rw [cast_cast]
                        exact mem_cast_triple_01_2_proj (hbk_type.trans h_bk_tup) h_c0 h_c1 h_c2 _ _ _
                      have h_er_carrier : hvalid.ctx.carrier innerU.eraseSlotTy = A_u := h_adt_er
                      have h_pipe_in_ty : (A_u × A_u) = rightProdType ((pipeInSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hpi2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have h_pipe_out_ty : (A_u × A_u) = rightProdType ((pipeOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hpo2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have h_main_in_ty : (A_u × A_u) = rightProdType ((mainInSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hmi2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have h_main_out_ty : (A_u × A_u) = rightProdType ((mainOutSlotTysAt info ρ₂).map hvalid.ctx.carrier) := by
                        rw [hmo2]; dsimp only [List.map, rightProdType]; rw [h_er_carrier]
                      have hn_in2_len : (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₂)).length = 2 := by
                        rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                        rw [SymTy.nestedMutInnerSlotsAt.eq_def, SymTy.nestedMutInnerSlotsAt.eq_def]
                        have hnoReg_all := (SymTy.hasNoRegions_iff_allRegions_nil innerU).mp hnoRegU
                        have hsh_ref : (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk = true := by
                          rw [SymTy.nestedMutShapeOk.eq_def]; exact SymTy.hasBorrows_false_imp_nestedMutShapeOk innerU hbU
                        have hcon_ref : (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂ = true := by
                          simp [SymTy.containsRegion, SymTy.allRegions, hnoReg_all]
                        have hgb_ref : (SymTy.ref ρ₂ innerU .Mut).giveBackSlotTy? [ρ₂] = some innerU.eraseSlotTy := by
                          rw [SymTy.giveBackSlotTy?.eq_def]; dsimp only; simp
                        have hc1 : (ρ₂ != .erased && ρ₀ != .erased && ρ₀ != ρ₂ &&
                            (SymTy.ref ρ₂ innerU .Mut).hasBorrows && (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk &&
                            (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂) = true := by
                          simp [hne₀, hne₂, hdiff₀₂, hbor_ref, hsh_ref, hcon_ref]
                        have hc2 : (ρ₂ != .erased && ρ₁ != .erased && ρ₁ != ρ₂ &&
                            (SymTy.ref ρ₂ innerU .Mut).hasBorrows && (SymTy.ref ρ₂ innerU .Mut).nestedMutShapeOk &&
                            (SymTy.ref ρ₂ innerU .Mut).containsRegion ρ₂) = true := by
                          simp [hne₁, hne₂, hdiff₁₂, hbor_ref, hsh_ref, hcon_ref]
                        dsimp only; simp only [hc1, hc2, ↓reduceIte, hgb_ref]; rfl
                      have hn_out2_len : (info.sig.output.nestedMutInnerSlotsAt ρ₂).length = 0 := by
                        rw [hsig_out, SymTy.nestedMutInnerSlotsAt.eq_def]; rfl
                      isplitl [Haddr_x Hpts_x']
                      · unfold IndexedMainBackClosureSpec
                        iintro %a_in %Ψ_back Hpool_b _ Hk_back
                        irevert Hk_back; rw [hmut0_eq, hnest_nil ρ₀ (Or.inl rfl)]; iintro Hk_back
                        have hcl_eq : (cast h_bk_tup bk_raw).1 a_in =
                            _root_.Pure.pure (cast (by rw [hmo0]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.2) := by
                          rw [h_bk_proj]
                          exact mem_cast_closure1_app h_c0 rfl (by rw [hmi0]; rfl)
                            (by rw [hmo0]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.2 a_in
                        rw [hcl_eq, wpWith_pure]; imodintro
                        iapply Hk_back $$ Hpool_b
                        have hunp0 : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₀)
                            (cast (by rw [hmo0]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.2) =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm a_in_pair.2⟩] := by
                          have h := mem_unpackRightProd_singleton_cast hvalid.ctx hmo0 (cast h_adt_er.symm a_in_pair.2)
                          rwa [cast_cast] at h
                        rw [hunp0]
                        have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₀)).length = 1 := by
                          rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def, hdiff₀₁.symm]
                        have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₀)).length = 0 := by
                          rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                          rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                        have hn0 : (if info.sig.nestedInnerRegions.contains ρ₀ then
                            info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₀) else []).length = 0 := by
                          rw [hno_ni0]; rfl
                        unfold IndexedOwnMainSlotTuple
                        rw [hd1, hp0, hn0]
                        simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                          List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact]
                        isplitl [Haddr_x Hpts_x']
                        · isplitl [Haddr_x Hpts_x']
                          · rw [ownMutBindPlace_none hvalid.env hvalid.ctx hvalid.bridge γt b_x _ _ hres_bx]
                            iexists (.Ptr b_y2.place.ptr), (.Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee))
                            isplitr; · ipureintro; exact hal_x
                            iframe Haddr_x Hpts_x' Hinb_x
                          · itrivial
                        · isplitr; · itrivial
                          isplitr; · itrivial
                          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                      isplitl [Haddr_y Hpts_y']
                      · unfold IndexedMainBackClosureSpec
                        iintro %a_in %Ψ_back Hpool_b _ Hk_back
                        irevert Hk_back; rw [hmut1_eq, hnest_nil ρ₁ (Or.inr rfl)]; iintro Hk_back
                        have hcl_eq : (cast h_bk_tup bk_raw).2.1 a_in =
                            _root_.Pure.pure (cast (by rw [hmo1]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.1) := by
                          rw [h_bk_proj]
                          exact mem_cast_closure1_app h_c1 rfl (by rw [hmi1]; rfl)
                            (by rw [hmo1]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.1 a_in
                        rw [hcl_eq, wpWith_pure]; imodintro
                        iapply Hk_back $$ Hpool_b
                        have hunp1 : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₁)
                            (cast (by rw [hmo1]; simp [rightProdType]; exact h_adt_er.symm) a_in_pair.1) =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm a_in_pair.1⟩] := by
                          have h := mem_unpackRightProd_singleton_cast hvalid.ctx hmo1 (cast h_adt_er.symm a_in_pair.1)
                          rwa [cast_cast] at h
                        rw [hunp1]
                        have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₁)).length = 1 := by
                          rw [hsig_in]; simp [SymTy.directMutSlotTysAt.eq_def, hdiff₀₁]
                        have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₁)).length = 0 := by
                          rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                          rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                        have hn0 : (if info.sig.nestedInnerRegions.contains ρ₁ then
                            info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₁) else []).length = 0 := by
                          rw [hno_ni1]; rfl
                        unfold IndexedOwnMainSlotTuple
                        rw [hd1, hp0, hn0]
                        simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                          List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact]
                        isplitl [Haddr_y Hpts_y']
                        · isplitl [Haddr_y Hpts_y']
                          · rw [ownMutBindPlace_none hvalid.env hvalid.ctx hvalid.bridge γt b_y _ _ hres_by]
                            iexists (.Ptr b_x2.place.ptr), (.Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee))
                            isplitr; · ipureintro; exact hal_y
                            iframe Haddr_y Hpts_y' Hinb_y
                          · itrivial
                        · isplitr; · itrivial
                          isplitr; · itrivial
                          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                      isplitr
                      · unfold IndexedPipeBackClosureSpec
                        iintro %a_in %Ψ_pipe Hpool_b Hnest_in _ Hk_pipe
                        let p_in : A_u × A_u := cast h_pipe_in_ty.symm a_in
                        have hunp_in : unpackRightProd hvalid.ctx (pipeInSlotTysAt info ρ₂) a_in =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩,
                             ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩] := by
                          have h := mem_unpackRightProd_pair_cast hvalid.ctx hpi2 h_adt_er.symm h_pipe_in_ty p_in
                          rw [cast_cast] at h; exact h
                        irevert Hnest_in
                        rw [hn_in2_len, hnest2_eq, hunp_in]
                        simp only [List.take_succ_cons, List.take_zero, OwnMutBindSlotsExact]
                        iintro ⟨Hb0, Hb1, _⟩
                        have hcl_eq : (cast h_bk_tup bk_raw).2.2.1 a_in =
                            _root_.Pure.pure (cast h_pipe_out_ty p_in) := by
                          rw [h_bk_proj]
                          exact mem_cast_id2_app_1 h_c2 rfl h_pipe_in_ty h_pipe_out_ty h_main_in_ty h_main_out_ty a_in
                        rw [hcl_eq, wpWith_pure]; imodintro
                        have hunp_out : unpackRightProd hvalid.ctx (pipeOutSlotTysAt info ρ₂) (cast h_pipe_out_ty p_in) =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩,
                             ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩] :=
                          mem_unpackRightProd_pair_cast hvalid.ctx hpo2 h_adt_er.symm h_pipe_out_ty p_in
                        iapply Hk_pipe $$ Hpool_b
                        · rw [hn_out2_len, hunp_out, List.take_zero]; simp only [OwnMutBindSlotsExact]; itrivial
                        · rw [hn_out2_len, hunp_out, List.drop_zero]
                          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                          isplitl [Hb0]
                          · dsimp only [wires]; simp; iexact Hb0
                          · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                            dsimp only [wires]; simp; iexact Hb1
                      · unfold IndexedMainBackClosureSpec
                        iintro %a_in %Ψ_back Hpool_b Hmain_in Hk_back
                        let p_in : A_u × A_u := cast h_main_in_ty.symm a_in
                        have hunp_in : unpackRightProd hvalid.ctx (mainInSlotTysAt info ρ₂) a_in =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩,
                             ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩] := by
                          have h := mem_unpackRightProd_pair_cast hvalid.ctx hmi2 h_adt_er.symm h_main_in_ty p_in
                          rw [cast_cast] at h; exact h
                        have hd0_in : (info.sig.output.directMutSlotTysAt ρ₂).length = 0 := by
                          rw [hsig_out, SymTy.directMutSlotTysAt.eq_def]; rfl
                        have hp0_in : (info.sig.output.projMutSlotTysAt ρ₂).length = 0 := by
                          rw [hsig_out, SymTy.projMutSlotTysAt.eq_def]; rfl
                        have hn0_in : (if info.sig.nestedInnerRegions.contains ρ₂ then
                            info.sig.output.nestedMutInnerSlotsAt ρ₂ else []).length = 0 := by
                          simp only [hyes_ni2, ↓reduceIte, hn_out2_len]
                        irevert Hmain_in; unfold IndexedOwnMainSlotTuple
                        rw [hd0_in, hp0_in, hn0_in, hunp_in]
                        dsimp only
                        rw [List.drop_zero, List.drop_zero, List.drop_zero,
                          BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_singleton.to_eq]
                        iintro ⟨_, _, _, Hb0, Hb1⟩
                        have hcl_eq : (cast h_bk_tup bk_raw).2.2.2 a_in =
                            _root_.Pure.pure (cast h_main_out_ty p_in) := by
                          rw [h_bk_proj]
                          exact mem_cast_id2_app_2 h_c2 rfl h_pipe_in_ty h_pipe_out_ty h_main_in_ty h_main_out_ty a_in
                        rw [hcl_eq, wpWith_pure]; imodintro
                        irevert Hk_back; rw [hmut2_eq, hnest2_eq]; iintro Hk_back
                        iapply Hk_back $$ Hpool_b
                        have hd0_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ₂)).length = 0 := by
                          rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                          rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def]
                          simp [beq_false_of_ne hdiff₀₂, beq_false_of_ne hdiff₁₂]
                        have hp0_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ₂)).length = 0 := by
                          rw [hsig_in, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                          rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                        have hn2_out : (if info.sig.nestedInnerRegions.contains ρ₂ then
                            info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ₂) else []).length = 2 := by
                          simp only [hyes_ni2, ↓reduceIte, hn_in2_len]
                        have hunp_out : unpackRightProd hvalid.ctx (mainOutSlotTysAt info ρ₂) (cast h_main_out_ty p_in) =
                            [⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.1⟩,
                             ⟨innerU.eraseSlotTy, cast h_adt_er.symm p_in.2⟩] :=
                          mem_unpackRightProd_pair_cast hvalid.ctx hmo2 h_adt_er.symm h_main_out_ty p_in
                        dsimp only [IndexedOwnMainSlotTuple]
                        rw [hd0_out, hp0_out, hn2_out, hunp_out]
                        simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
                          OwnMutBindSlotsExact, OwnProjAdtSlotsExact]
                        isplitr; · itrivial
                        isplitr; · itrivial
                        isplitl [Hb0 Hb1]
                        · isplitl [Hb0]; · irevert Hb0; dsimp only [wires]; simp; iintro Hb0; iexact Hb0
                          isplitl [Hb1]; · irevert Hb1; dsimp only [wires]; simp; iintro Hb1; iexact Hb1
                          itrivial
                        · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                    · unfold ShrReturnWands
                      rw [hact_eq]
                      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                      isplitr
                      · iintro _; rw [hshr_nil ρ₀]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                        isplitr
                        · iintro _; rw [hshr_nil ρ₁]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                        · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                          iintro _; rw [hshr_nil ρ₂]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
                  · rw [wpWith_pure]; imodintro; iexact Hψ_it

/-- Canonical `CrateMode2FnEntry` builder for `core::mem::swap<&'2 mut U>`. -/
noncomputable def mkMemSwapMutRefMode2Entry {krate : Crate}
    (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (fnName : FnName) (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true) :
    CrateMode2FnEntry Eff krate where
  polyFunId      := polyFunId
  fd_poly        := fd_poly
  fd_inst        := fd_inst
  adtMap         := adtMap
  sig_poly       := memSwapPolySig
  gs             := gs
  callerOutlives := callerOutlives
  fnName         := fnName
  fModel         := memSwapMutRefITree fd_poly fd_inst adtMap gs callerOutlives ρ₀ ρ₁ ρ₂ innerU
    hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU

/-- Indexed soundness proof (`memSwapMutRefMode2FnSpec`) for `mkMemSwapMutRefMode2Entry`. -/
theorem mkMemSwapMutRefMode2Entry_sound_indexed {krate : Crate}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (fnName : FnName) (ρ₀ ρ₁ ρ₂ : RegionVar) (innerU : SymTy)
    (hreg_nr : 2 ≤ gs.numRegions) (hty_nt : 1 ≤ gs.numTypes)
    (hreg₀ : gs.regSubst 0 = ρ₀) (hreg₁ : gs.regSubst 1 = ρ₁)
    (hty₀ : gs.tySubst 0 = .ref ρ₂ innerU .Mut)
    (hne₀ : ρ₀ ≠ .erased) (hne₁ : ρ₁ ≠ .erased) (hne₂ : ρ₂ ≠ .erased)
    (hdiff₀₁ : ρ₀ ≠ ρ₁) (hdiff₀₂ : ρ₀ ≠ ρ₂) (hdiff₁₂ : ρ₁ ≠ ρ₂)
    (hbU : innerU.hasBorrows = false) (hnoRegU : innerU.hasNoRegions = true)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (mfn : Function) (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
          (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF),
          ⌜pc.env.prog.functions.get fnName = some mfn⌝ -∗
          lfn_wp pc TermPost mfn (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap 64 {}) (mfn : Function),
        ∃ (H_U : HiTyRel T GF Eff pc) (a0 a1 : LocalName),
          H_U.semInterp.resolvedTy.pointee.layout.isSized = true ∧
          hvalid.env.resolve? innerU = some H_U ∧ mfn.args = [a0, a1]) :
    let e := mkMemSwapMutRefMode2Entry (Eff := Eff) polyFunId fd_poly fd_inst adtMap gs callerOutlives
      fnName ρ₀ ρ₁ ρ₂ innerU hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂ hbU hnoRegU
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
        (hadt : hvalid.ctx.adtMap = e.adtMap) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)),
        ⌜pc.env.prog.functions.get e.fnName = some mfn ∧
          ∀ b ∈ binds.mutBinds ρ₀ ++ binds.mutBinds ρ₁,
            hvalid.env.resolve? b.innerTy = none ∧
            (PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds T b.place (Target.ptrSize T))⌝ -∗
        lfn_wp pc TermPost mfn
          (memSwapMutRefMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
            e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) := by
  intro e
  dsimp only [e, mkMemSwapMutRefMode2Entry, CrateMode2FnEntry.evalWith]
  iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hadt %mfn %binds ⟨%hfn, %hb_ok⟩
  obtain ⟨H_U, a0, a1, hsized_U, hres_U, hargs_fn⟩ := hResolved hvalid mfn
  iapply (memSwap_mutRef_mode2FnSpec_of_core MSpecs TermPost hvalid hadt gs callerOutlives
    ρ₀ ρ₁ ρ₂ innerU H_U hreg_nr hty_nt hreg₀ hreg₁ hty₀ hne₀ hne₁ hne₂ hdiff₀₁ hdiff₀₂ hdiff₁₂
    hbU hnoRegU hres_U hsized_U binds hb_ok mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
  iintro %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ
  ihave Hc := hCore $$ [Hsglob Hspecs]
  · isplitr; · iexact Hsglob
    iexact Hspecs
  iapply Hc $$ %mfn %H_T %hsized %p_x %p_y %a_x %a_y %v_x %v_y %Ψ []
  ipureintro; exact hfn

end MemSwapMutRefMode2

end Aeneas.Stdlib
