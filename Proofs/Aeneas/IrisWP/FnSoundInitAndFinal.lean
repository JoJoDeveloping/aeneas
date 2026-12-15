/-
  Wave-3C Phase-2 Entry Initialization, Exit Extraction, Back-Closure Synthesis, & `fnSound_initAndFinal`
  (`Aeneas.IrisWP.FnSoundInitAndFinal`, Milestone `M64` Part 2 / Phase 2).

  Imports `FnSoundInitAndFinalCore` (`FnSoundInitAndFinalCore_p2_stage.lean`) so both modules
  stay cleanly `≤ 3,450` LoC (`0` unproved goals, `0` banned tokens):
  - **Section 2b (`M64_init`)**: `mkHalfShrPinEntry*`, `initSymDag_register_frame`,
      `initSymDag_statRes_build` (crate globals via `Ω₀.crateStaticView sc.sglob`),
      `initSymDag_dynStatRes_build` (dynamic `&'static T` `sharedStatic` inputs via `DynStaticShrLoanReserve`),
      `InitSymPack`, `initSymDag_interp_assemble` (raw-`Ω` `SymEnvCoherence`, `vals_symB := env₀.vals`,
      `SymBLeafCoherent`, `FullRootLoanMapInj`, single-witness `charonExtPinHook`), and
      concrete `InitArgDecomp` / `initSymDag_stateInterp_init`.
  - **Section 3 (`M64_exit`)**: `finalDagWirePreds`, `finalSymDag_unpack_stateInterp` (via
      `CharonStateInterp_extPin_elim` on `charonExtPinHook`), concrete `finalSymDag_tearNonRetSlots`
      (via `hasNonRetOuterEnvLoan = false` + `deinit_ownValPlace`), concrete `finalSymDag_retCall_*`
      (via `FinalRetExtract` + `OwnValPlace_hi_load_val`), single-witness `finalSymDag_extract_ownCallRet`,
      `finalSymDag_abs_split` (discharging `hsplit_abs`), `finalSymDag_mainBackClosure_of_ownAbsDag`,
      `finalSymDag_pipeBackClosure_of_ownAbsDag`, `finalSymDag_synthesizeBackTuple` (`pipe` + `main`),
      `finalSymDag_extract_mainAbsShrEntry`, `finalSymDag_extract_initExtShrTokens`,
      `finalSymDag_shrReturnWands_flat`, and top-level `fnSound_initAndFinal`.
  - **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.FnSoundInitAndFinalCore
import Proofs.Aeneas.Sym.StateWF.FinalSymWF
import Proofs.Aeneas.HiRel.DeinitRaw
import Proofs.LLBC.LiveTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 2b: `InitSymDag` Frame Registration, Static Reserves, & Entry Assembly (`M64_init`) -/

section InitSymDagEntryFull

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

instance {P : Type} : Inhabited (ThinPointer P) := ⟨{ addr := 0, provenance := none }⟩

/-- Rescaled initial shared-loan pin entry halving `b_in.H_in.shrHiPlace γt b_in.q` into
    two `b_in.q.half` tokens (`A_ext` external pin + `A_out` internal root) with
    `isScaledHi = true` and `isCallRetHi = false`. -/
noncomputable def mkHalfShrPinEntry (b : ShrPlaceBind T GF Eff pc) : ShrLoanPinEntry T GF Eff pc :=
  .compound (.loanMut 0) true
    (fun γt q ℓ_phys => hiLoanShrTok b.H_in γt (q.mul b.q.half) ℓ_phys b.a_hi b.w b.u)
    (fun γt ℓ_phys => (ShrLoanPinEntry.hi b.H_in b.a_hi b.w b.u (some b.q.half)).instFractionalTokOf γt ℓ_phys)
    none (fun _ h => by cases h)

@[simp] theorem mkHalfShrPinEntry_isScaledHi (b : ShrPlaceBind T GF Eff pc) :
    (mkHalfShrPinEntry b).isScaledHi = true := rfl
@[simp] theorem mkHalfShrPinEntry_isCallRetHi (b : ShrPlaceBind T GF Eff pc) :
    (mkHalfShrPinEntry b).isCallRetHi = false := rfl

theorem mkHalfShrPinEntry_split (b : ShrPlaceBind T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys_ext : LLBC.Loan) :
    (ℓ_phys_ext ↦addr b.place) ∗ (b.loan ↦addr b.place) ∗
      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
      (mkHalfShrPinEntry b).tokOf γt 1 ℓ_phys_ext ∗
      (mkHalfShrPinEntry b).tokOf γt 1 b.loan := by
  iintro ⟨#Hext, #Hout, Hshr⟩
  icases (b.H_in.shrHiPlace_half γt b.q b.place b.a_hi b.w b.u).mp $$ Hshr with ⟨H1, H2⟩
  dsimp only [mkHalfShrPinEntry, ShrLoanPinEntry.tokOf]
  rw [Qp.one_mul]
  isplitl [H1]
  · iapply hiLoanShrTok_of_shrHiPlace $$ Hext H1
  · iapply hiLoanShrTok_of_shrHiPlace $$ Hout H2

theorem mkHalfShrPinEntry_combine (b : ShrPlaceBind T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys_ext : LLBC.Loan) :
    (ℓ_phys_ext ↦addr b.place) -∗
      (b.loan ↦addr b.place) -∗
      (mkHalfShrPinEntry b).tokOf γt 1 ℓ_phys_ext -∗
      (mkHalfShrPinEntry b).tokOf γt 1 b.loan -∗
      (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
  dsimp only [mkHalfShrPinEntry, ShrLoanPinEntry.tokOf]
  rw [Qp.one_mul]
  iintro #Hext #Hout H1 H2
  icases hiLoanShrTok_addr_agree b.H_in γt b.q.half ℓ_phys_ext b.place b.a_hi b.w b.u $$ Hext H1 with ⟨_, Hs1⟩
  icases hiLoanShrTok_addr_agree b.H_in γt b.q.half b.loan b.place b.a_hi b.w b.u $$ Hout H2 with ⟨_, Hs2⟩
  isplitr; · iexact Hout
  iapply (b.H_in.shrHiPlace_half γt b.q b.place b.a_hi b.w b.u).mpr
  iframe Hs1 Hs2

private theorem fn_place_widen_none_eq (ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId)
    (hprov : ptr.provenance = some (id, ())) :
    ({ ptr := ptr.widen none, aligned := true } : MrPlace) = stackPlace id ptr.addr := by
  rcases ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov; rfl

omit [Target T] [LLBCBaseGS GF] in
/-- Mutual exclusion of two full `.own 1` `alloc_alive` tokens on the same `AllocId`. -/
theorem init_alloc_alive_excl (id : AllocId) (k₁ k₂ : AllocationKind) (ba₁ ba₂ : Address)
    (sz₁ sz₂ : Size) (al₁ al₂ : Align) :
    alloc_info (T := T) (GF := GF) id k₁ ba₁ sz₁ al₁ -∗
    alloc_info (T := T) (GF := GF) id k₂ ba₂ sz₂ al₂ -∗
    alloc_alive (T := T) (GF := GF) id k₁ sz₁ (.own 1) -∗
    alloc_alive (T := T) (GF := GF) id k₂ sz₂ (.own 1) -∗
    ⌜False⌝ := by
  iintro #Hi1 #Hi2 Hal1 Hal2
  ihave %heq := alloc_info_agree (T := T) (GF := GF) id k₁ k₂ ba₁ ba₂ sz₁ sz₂ al₁ al₂ $$ Hi1 Hi2
  obtain ⟨rfl, _, rfl, _⟩ := heq
  icombine Hal1 Hal2 gives %hv
  ipureintro
  have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op hv
  exact (by decide : ¬ ((1 : Rat) < 1)) hlt

omit [LLBCBaseGS GF] in
private theorem live_frame_ret_ne_arg (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : _root_.MiniRust.Ty)
    (e : LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × _root_.MiniRust.Ty)) (id_r id_a : AllocId)
    (hr : ret_ptr.provenance = some (id_r, ())) (ha : e.2.1.provenance = some (id_a, ())) :
    live_frame_ret_pts T env fr ret_ptr ret_ty ∗ live_frame_arg_pts T env fr e ⊢@{IProp GF}
      ⌜id_r ≠ id_a⌝ ∗ live_frame_ret_pts T env fr ret_ptr ret_ty ∗ live_frame_arg_pts T env fr e := by
  by_cases h : id_r = id_a
  · cases h
    unfold live_frame_ret_pts live_frame_arg_pts
    iintro ⟨⟨%id0, %sz0, %al0, %⟨_, hp0, _, _, hl0, _⟩, Htok0, Hun0⟩,
      ⟨%id1, %sz1, %al1, %ct1, %⟨_, _, hc1, hp1, _, _, hl1, _⟩, Htok1, Hpts1⟩⟩
    iexfalso
    have heq0 : id_r = id0 := by rw [hr] at hp0; cases hp0; rfl
    have heq1 : id_r = id1 := by rw [ha] at hp1; cases hp1; rfl
    cases heq0; cases heq1; have hlay1 : e.2.2.2.layout? T = some (.Sized sz1 al1) := (checkAbiCompatibility_layout T e.2.2.2 ct1 hc1).1.trans hl1
    irevert Hun0 Hpts1; rw [fn_place_widen_none_eq ret_ptr id_r hr, fn_place_widen_none_eq e.2.1 id_r ha]; iintro Hun0 Hpts1
    icases live_place_pts_uninit_to_whole_alloc env id_r .Stack ret_ptr.addr sz0 al0 ret_ty hl0 $$ [Htok0 Hun0] with ⟨%_, %_, #Hi0, Hal0, _⟩; · { unfold stackPlace ThinPointer.widen; iframe Htok0 Hun0 }
    icases stackSlotTok_live_place_pts_to_place_pts_and_alive env id_r .Stack e.2.1.addr sz1 al1 e.2.2.1 e.2.2.2 hlay1 $$ [Htok1 Hpts1] with ⟨#Hi1, Hal1, _⟩; · { unfold stackPlace ThinPointer.widen; iframe Htok1 Hpts1 }
    iapply (init_alloc_alive_excl id_r .Stack .Stack ret_ptr.addr e.2.1.addr sz0 sz1 al0 al1) $$ Hi0 Hi1 Hal0 Hal1
  · iintro ⟨Hr, Ha⟩
    isplitr
    · ipureintro; exact h
    · iframe Hr Ha

omit [LLBCBaseGS GF] in
private theorem live_frame_arg_ne_arg (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T))
    (e₁ e₂ : LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × _root_.MiniRust.Ty)) (id₁ id₂ : AllocId)
    (h1 : e₁.2.1.provenance = some (id₁, ())) (h2 : e₂.2.1.provenance = some (id₂, ())) :
    live_frame_arg_pts T env fr e₁ ∗ live_frame_arg_pts T env fr e₂ ⊢@{IProp GF}
      ⌜id₁ ≠ id₂⌝ ∗ live_frame_arg_pts T env fr e₁ ∗ live_frame_arg_pts T env fr e₂ := by
  by_cases h : id₁ = id₂
  · cases h
    unfold live_frame_arg_pts
    iintro ⟨⟨%i1, %s1, %a1, %c1, %⟨_, _, hc1, hp1, _, _, hl1, _⟩, Ht1, Hp1⟩,
      ⟨%i2, %s2, %a2, %c2, %⟨_, _, hc2, hp2, _, _, hl2, _⟩, Ht2, Hp2⟩⟩
    iexfalso
    have he1 : id₁ = i1 := by rw [h1] at hp1; cases hp1; rfl
    have he2 : id₁ = i2 := by rw [h2] at hp2; cases hp2; rfl
    cases he1; cases he2
    have hly1 : e₁.2.2.2.layout? T = some (.Sized s1 a1) := (checkAbiCompatibility_layout T e₁.2.2.2 c1 hc1).1.trans hl1
    have hly2 : e₂.2.2.2.layout? T = some (.Sized s2 a2) := (checkAbiCompatibility_layout T e₂.2.2.2 c2 hc2).1.trans hl2
    irevert Hp1 Hp2; rw [fn_place_widen_none_eq e₁.2.1 id₁ h1, fn_place_widen_none_eq e₂.2.1 id₁ h2]; iintro Hp1 Hp2
    icases stackSlotTok_live_place_pts_to_place_pts_and_alive env id₁ .Stack e₁.2.1.addr s1 a1 e₁.2.2.1 e₁.2.2.2 hly1 $$ [Ht1 Hp1] with ⟨#Hi1, Hal1, _⟩; · { unfold stackPlace ThinPointer.widen; iframe Ht1 Hp1 }
    icases stackSlotTok_live_place_pts_to_place_pts_and_alive env id₁ .Stack e₂.2.1.addr s2 a2 e₂.2.2.1 e₂.2.2.2 hly2 $$ [Ht2 Hp2] with ⟨#Hi2, Hal2, _⟩; · { unfold stackPlace ThinPointer.widen; iframe Ht2 Hp2 }
    iapply (init_alloc_alive_excl id₁ .Stack .Stack e₁.2.1.addr e₂.2.1.addr s1 s2 a1 a2) $$ Hi1 Hi2 Hal1 Hal2
  · iintro ⟨H1, H2⟩
    isplitr
    · ipureintro; exact h
    · iframe H1 H2

omit [LLBCBaseGS GF] in
/-- Extract `⌜(ret_id :: arg_ids).Nodup⌝` from disjointness of full `.own 1` allocations
    without consuming `live_frame_ret_pts` or `listSep (live_frame_arg_pts ...)`. -/
theorem init_frame_ptrs_nodup (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : _root_.MiniRust.Ty) (ret_id : AllocId) (hr : ret_ptr.provenance = some (ret_id, ())) :
    ∀ (es : List (LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × _root_.MiniRust.Ty)))
      (ids : List AllocId) (_ : es.length = ids.length) (_ : ∀ p ∈ es.zip ids, p.1.2.1.provenance = some (p.2, ())),
    live_frame_ret_pts T env fr ret_ptr ret_ty ∗ listSep (live_frame_arg_pts T env fr) es ⊢@{IProp GF}
      ⌜(ret_id :: ids).Nodup⌝ ∗ live_frame_ret_pts T env fr ret_ptr ret_ty ∗ listSep (live_frame_arg_pts T env fr) es := by
  intro es; induction es with
  | nil =>
    intro ids hlen _
    cases ids with
    | cons _ _ => simp at hlen
    | nil =>
      iintro ⟨Hr, Hnil⟩
      isplitr
      · ipureintro; exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
      · iframe Hr Hnil
  | cons e es ih =>
    intro ids hlen hp
    cases ids with
    | nil => simp at hlen
    | cons a ids' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ha : e.2.1.provenance = some (a, ()) := hp (e, a) (.head _)
      have htl : ∀ p ∈ es.zip ids', p.1.2.1.provenance = some (p.2, ()) := fun p hm => hp p (.tail _ hm)
      dsimp only [listSep]
      iintro ⟨Hr, ⟨He, Hes⟩⟩
      icases live_frame_ret_ne_arg env fr ret_ptr ret_ty e ret_id a hr ha $$ [Hr He] with ⟨%hne, Hr', He'⟩; · iframe Hr He
      icases ih ids' hlen htl $$ [Hr' Hes] with ⟨%hnd_r, Hr'', Hes'⟩; · iframe Hr' Hes
      have hnot_in : ∀ (xs : List (LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × _root_.MiniRust.Ty)))
          (is : List AllocId) (_ : xs.length = is.length) (_ : ∀ p ∈ xs.zip is, p.1.2.1.provenance = some (p.2, ())),
          live_frame_arg_pts T env fr e ∗ listSep (live_frame_arg_pts T env fr) xs ⊢@{IProp GF}
            ⌜a ∉ is⌝ ∗ live_frame_arg_pts T env fr e ∗ listSep (live_frame_arg_pts T env fr) xs := by
        intro xs; induction xs with
        | nil =>
          intro is hl _
          cases is with
          | cons _ _ => simp at hl
          | nil =>
            iintro ⟨Hx, H0⟩
            isplitr
            · ipureintro; intro h; cases h
            · iframe Hx H0
        | cons x xs ihx =>
          intro is hl hpx
          cases is with
          | nil => simp at hl
          | cons i' is' =>
            simp only [List.length_cons, Nat.succ.injEq] at hl
            dsimp only [listSep]
            iintro ⟨Hx, ⟨Hx0, Hxs⟩⟩
            icases live_frame_arg_ne_arg env fr e x a i' ha (hpx (x, i') (.head _)) $$ [Hx Hx0] with ⟨%hne', Hx', Hx0'⟩; · iframe Hx Hx0
            icases ihx is' hl (fun p hm => hpx p (.tail _ hm)) $$ [Hx' Hxs] with ⟨%hni, Hx'', Hxs'⟩; · iframe Hx' Hxs
            isplitr
            · ipureintro
              intro hm
              rcases List.mem_cons.mp hm with rfl | htl
              · exact hne' rfl
              · exact hni htl
            · iframe Hx'' Hx0' Hxs'
      icases hnot_in es ids' hlen htl $$ [He' Hes'] with ⟨%hnot, He'', Hes''⟩; · iframe He' Hes'
      have hnd_r' := List.nodup_cons.mp hnd_r
      isplitr
      · ipureintro; refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hnot, hnd_r'.2⟩⟩
        rcases List.mem_cons.mp hm with rfl | htl'; exact hne rfl; exact hnd_r'.1 htl'
      · iframe Hr'' He'' Hes''

/-- Register an initialized argument slot list into `(frameMapAuth γf Ω ∗ ownFrameCells κ γt Ω)`
    given pairwise fresh `id ∉ allocIdsOf Ω`, building `LLBCFrame κ γt γf` and `locOwn`s. -/
theorem init_register_args_from_map {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName) (Ω : RtLocMap GhostSlotVal)
    (slots : List (AllocId × Address × Size × Align × PolyTyId × ResolvedTy × LLBCVal))
    (hnd : (slots.map Prod.fst).Nodup) (hf : ∀ s ∈ slots, s.1 ∉ allocIdsOf Ω)
    (hres : ∀ s ∈ slots, κ.resolvePoly? s.2.2.2.2.1 false 64 = .ok s.2.2.2.2.2.1)
    (hlay : ∀ s ∈ slots, s.2.2.2.2.2.1.ty.layout? T = some (.Sized s.2.2.1 s.2.2.2.1)) :
    frameMapAuth (GF := GF) γf Ω -∗ ownFrameCells κ γt Ω -∗
    ([∗list] s ∈ slots, stackSlotTok T s.1 .Stack s.2.1 s.2.2.1 s.2.2.2.1 ∗ ownValPlace κ γt (stackPlace s.1 s.2.1) s.2.2.2.2.1 s.2.2.2.2.2.2) ==∗
      LLBCFrame κ γt γf ∗ ([∗list] s ∈ slots, locOwn (GF := GF) γf (.alloc s.1) s.2.2.2.2.1 s.2.2.2.2.2.2) := by
  induction slots generalizing Ω with
  | nil =>
    iintro Hauth Hcells _
    imodintro
    isplitl [Hauth Hcells]
    · unfold LLBCFrame; iexists Ω; iframe Hauth Hcells
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons s rest ih =>
    rcases s with ⟨id, ba, sz, al, pty, rty, v_l⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnone : Iris.Std.get? Ω (.alloc id) = none := allocIdsOf_not_mem_get_none Ω id (hf _ (.head _))
    iintro Hauth Hcells Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨⟨Htok, Hval⟩, Hrest⟩
    imod frameMap_insert (.alloc id) ⟨pty, v_l⟩ hnone $$ Hauth with ⟨Hauth', Hfrag⟩
    ihave Hcells' : ownFrameCells κ γt (Iris.Std.insert Ω (.alloc id) ⟨pty, v_l⟩) $$ [Htok Hval Hcells]
    · iapply (ownFrameCells_insert κ γt hnone).mpr
      isplitr [Hcells]
      · unfold locCells
        iexists ba, sz, al, rty
        isplitr
        · ipureintro; exact ⟨hres _ (.head _), hlay _ (.head _)⟩
        · iframe Htok Hval
      · iexact Hcells
    have hf' : ∀ q ∈ rest, q.1 ∉ allocIdsOf (Iris.Std.insert Ω (.alloc id) ⟨pty, v_l⟩) := fun q hq hm => by
      rw [allocIdsOf, List.mem_filterMap] at hm
      rcases hm with ⟨⟨k, sl⟩, hmem, hkq⟩
      cases k with
      | anon _ => simp at hkq
      | alloc id' =>
        simp only [Option.some.injEq] at hkq; subst hkq
        have hg := (LawfulFiniteMap.toList_get (m := Iris.Std.insert Ω (.alloc id) ⟨pty, v_l⟩) (k := .alloc q.1) (v := sl)).mp hmem
        have hne : q.1 ≠ id := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [Iris.Std.get?_insert_ne (by intro h; cases h; exact hne rfl)] at hg
        exact hf q (.tail _ hq) (by
          rw [allocIdsOf, List.mem_filterMap]
          exact ⟨(.alloc q.1, sl), (LawfulFiniteMap.toList_get (m := Ω) (k := .alloc q.1) (v := sl)).mpr hg, rfl⟩)
    imod ih (Iris.Std.insert Ω (.alloc id) ⟨pty, v_l⟩) hnd.2 hf' (fun x hx => hres x (.tail _ hx)) (fun x hx => hlay x (.tail _ hx)) $$ Hauth' Hcells' Hrest with ⟨Hframe, Howns⟩
    imodintro
    iframe Hframe
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hfrag]
    · unfold locOwn; iexact Hfrag
    · iexact Howns

/-- Cofinite `bupd` variant of `alloc_fresh_phys_root_loan` (`loanAddrTok_alloc_cofinite`). -/
theorem init_alloc_fresh_phys_root_loan_bupd (sglob : StaticGlobalEnv T GF Eff pc)
    (usedPhys : List LLBC.Loan) (p : MrPlace) :
    ⊢@{IProp GF} |==>
      ∃ ℓ_phys : LLBC.Loan,
        ⌜ℓ_phys ∉ usedPhys ∧ ∀ e ∈ sglob.entries, ℓ_phys ≠ e.staticLoan⌝ ∗
        (ℓ_phys ↦addr p) := by
  imod (loanAddrTok_alloc_cofinite (GF := GF) (usedPhys ++ sglob.entries.map (·.staticLoan)) p) with
    ⟨%ℓ_phys, %hnot, #Haddr⟩
  imodintro
  iexists ℓ_phys
  isplitr
  · ipureintro
    refine ⟨fun hm => hnot (List.mem_append_left _ hm), fun e he heq => ?_⟩
    exact hnot (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, heq.symm⟩))
  · iexact Haddr

/-- Cofinite `|==>` version of `init_alloc_half_shrPlaceBind` allocating `ℓ_phys_ext` without `|={⊤}=>`. -/
theorem init_alloc_half_shrPlaceBind_bupd (sglob : StaticGlobalEnv T GF Eff pc) (γt : LLBCThreadId)
    (usedPhys : List LLBC.Loan) (b : ShrPlaceBind T GF Eff pc) :
    (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
      |==> ∃ ℓ_phys_ext : LLBC.Loan,
        ⌜ℓ_phys_ext ∉ usedPhys ∧ ∀ e ∈ sglob.entries, ℓ_phys_ext ≠ e.staticLoan⌝ ∗
        (mkHalfShrPinEntry b).tokOf γt 1 ℓ_phys_ext ∗
        (mkHalfShrPinEntry b).tokOf γt (1 : Qp).half b.loan ∗
        (mkHalfShrPinEntry b).tokOf γt (1 : Qp).half b.loan := by
  iintro ⟨#Hout, Hshr⟩
  imod (init_alloc_fresh_phys_root_loan_bupd sglob usedPhys b.place) with ⟨%ℓ_phys_ext, %hfr, #Hext⟩
  icases mkHalfShrPinEntry_split b γt ℓ_phys_ext $$ [Hext Hout Hshr] with ⟨H1, H2⟩
  · iframe Hext Hout Hshr
  have hcomb := ((mkHalfShrPinEntry b).instFractionalTokOf γt b.loan).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hcomb
  icases hcomb.mp $$ H2 with ⟨H2a, H2b⟩
  imodintro; iexists ℓ_phys_ext
  isplitr; · ipureintro; exact hfr
  iframe H1 H2a H2b

/-- Allocate a fresh cofinite physical pin `ℓ_phys_ext` and split `b.H_in.shrHiPlace` into
    `(1 : Qp)` on `ℓ_phys_ext` (for `A_ext`'s `OwnAbsShrEntry`) and `1/2 + 1/2` on `b.loan`. -/
theorem init_alloc_half_shrPlaceBind (sglob : StaticGlobalEnv T GF Eff pc) (γt : LLBCThreadId)
    (usedPhys : List LLBC.Loan) (b : ShrPlaceBind T GF Eff pc) :
    (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
      |={⊤}=> ∃ ℓ_phys_ext : LLBC.Loan,
        ⌜ℓ_phys_ext ∉ usedPhys ∧ ∀ e ∈ sglob.entries, ℓ_phys_ext ≠ e.staticLoan⌝ ∗
        (mkHalfShrPinEntry b).tokOf γt 1 ℓ_phys_ext ∗
        (mkHalfShrPinEntry b).tokOf γt (1 : Qp).half b.loan ∗
        (mkHalfShrPinEntry b).tokOf γt (1 : Qp).half b.loan :=
  (init_alloc_half_shrPlaceBind_bupd sglob γt usedPhys b).trans (by iintro H; imod H; imodintro; iexact H)

private theorem fn_getElem?_zip {α β : Type _} (xs : List α) (ys : List β) (i : Nat) :
    (xs.zip ys)[i]? = match xs[i]?, ys[i]? with | some x, some y => some (x, y) | _, _ => none := by
  induction xs generalizing ys i with
  | nil => cases i <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => cases i <;> simp
    | cons y ys => cases i with | zero => rfl | succ i => simpa using ih ys i

/-- Register return local `0` (`live_frame_ret_pts`) and argument locals `1..argCount` into
    `LLBCFrame κ γt γf` from empty `∅` without duplicating `stackSlotTok` or `ownValPlace`. -/
theorem initSymDag_register_frame (κ : InstCtx T GF pc SemCtx.empty) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_pty : PolyTyId) (ret_rty : ResolvedTy) (ret_ty : _root_.MiniRust.Ty)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (arg_slots : List (AllocId × Address × Size × Align × PolyTyId × ResolvedTy × LLBCVal))
    (hret_res : κ.resolvePoly? ret_pty false 64 = .ok ret_rty)
    (hret_ty : ret_rty.ty = ret_ty)
    (hret_gp : ∃ ptyDef, getPolyTy? pc.bundle ret_pty = .ok ptyDef)
    (harg_len : arg_ptrs.length = args.length)
    (hsl_len : arg_slots.length = fr.func.args.length)
    (hf_arg_len : fr.func.args.length = arg_ptrs.length)
    (hsl_match : ∀ (i : Nat) (s : AllocId × Address × Size × Align × PolyTyId × ResolvedTy × LLBCVal)
      (loc : LocalName) (ptr : ThinPointer (BasicProvenance Unit)) (arg : MrValue × _root_.MiniRust.Ty),
      arg_slots[i]? = some s → fr.func.args[i]? = some loc → arg_ptrs[i]? = some ptr → args[i]? = some arg →
      ptr.provenance = some (s.1, ()) ∧ ptr.addr = s.2.1 ∧
      κ.resolvePoly? s.2.2.2.2.1 false 64 = .ok s.2.2.2.2.2.1 ∧
      s.2.2.2.2.2.1.ty.layout? T = some (.Sized s.2.2.1 s.2.2.2.1) ∧
      fr.func.locals.get loc = some s.2.2.2.2.2.1.ty) :
    frameMapAuth (GF := GF) γf (∅ : RtLocMap GhostSlotVal) -∗
    ownFrameCells κ γt (∅ : RtLocMap GhostSlotVal) -∗
    live_frame_ret_pts T pc.env fr ret_ptr ret_ty -∗
    live_frame_args_pts T pc.env fr fr.func.args arg_ptrs args -∗
    ([∗list] p ∈ (arg_slots.zip (fr.func.args.zip (arg_ptrs.zip args))),
      (stackSlotTok T p.1.1 .Stack p.2.2.1.addr p.1.2.2.1 p.1.2.2.2.1 ∗
       live_place_pts T pc.env { ptr := p.2.2.1.widen none, aligned := true } (.own 1) p.2.2.2.1 p.2.2.2.2) -∗
      (stackSlotTok T p.1.1 .Stack p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 ∗
       ownValPlace κ γt (stackPlace p.1.1 p.1.2.1) p.1.2.2.2.2.1 p.1.2.2.2.2.2.2)) ==∗
      ∃ (ret_id : AllocId) (ret_sz : Size) (ret_al : Align),
        ⌜fr.locals.get fr.func.ret = some ret_ptr ∧
          ret_ptr.provenance = some (ret_id, ()) ∧
          0 < ret_ptr.addr ∧ ret_al.isAligned ret_ptr.addr = true ∧
          ret_ty.layout? T = some (.Sized ret_sz ret_al) ∧
          SpecInt.inBounds (ret_ptr.addr + ret_sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        LLBCFrame κ γt γf ∗
        locOwn (GF := GF) γf (.alloc ret_id) ret_pty .bot ∗
        ([∗list] s ∈ arg_slots, locOwn (GF := GF) γf (.alloc s.1) s.2.2.2.2.1 s.2.2.2.2.2.2) := by
  iintro Hauth Hcells Hret Hargs Hconv
  irevert Hret Hargs; unfold live_frame_ret_pts live_frame_args_pts; iintro Hret Hargs
  icases Hret with ⟨%ret_id, %ret_sz, %ret_al, %⟨hfr_ret, hprov_r, hpos_r, hal_r, hlay_r, hinb_r⟩, Htok_r, Hun_r⟩
  have hzip_len : (fr.func.args.zip (arg_ptrs.zip args)).length = arg_slots.length := by
    simp [List.length_zip, hsl_len, hf_arg_len, harg_len]
  have hprov_zip : ∀ p ∈ (fr.func.args.zip (arg_ptrs.zip args)).zip (arg_slots.map Prod.fst),
      p.1.2.1.provenance = some (p.2, ()) := fun p hp => by
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hp
    rw [fn_getElem?_zip, List.getElem?_map] at hget
    cases hp1 : (fr.func.args.zip (arg_ptrs.zip args))[i]? <;> simp [hp1] at hget
    cases hs : arg_slots[i]? <;> simp [hs] at hget
    rcases hget with ⟨rfl, rfl⟩
    rw [fn_getElem?_zip] at hp1
    cases hf : fr.func.args[i]? <;> simp [hf] at hp1
    rw [fn_getElem?_zip] at hp1
    cases hpt : arg_ptrs[i]? <;> simp [hpt] at hp1
    cases ha : args[i]? <;> simp [ha] at hp1
    cases hp1
    exact (hsl_match i _ _ _ _ hs hf hpt ha).1
  icases init_frame_ptrs_nodup pc.env fr ret_ptr ret_ty ret_id hprov_r
      (fr.func.args.zip (arg_ptrs.zip args)) (arg_slots.map Prod.fst)
      (by simp [hzip_len]) hprov_zip $$ [Htok_r Hun_r Hargs] with ⟨%hnd_all, Hret', Hargs'⟩
  · isplitl [Htok_r Hun_r]
    · unfold live_frame_ret_pts
      iexists ret_id, ret_sz, ret_al
      isplitr
      · ipureintro; exact ⟨hfr_ret, hprov_r, hpos_r, hal_r, hlay_r, hinb_r⟩
      · iframe Htok_r Hun_r
    · iexact Hargs
  irevert Hret'; unfold live_frame_ret_pts; iintro Hret'
  icases Hret' with ⟨%ret_id', %ret_sz', %ret_al', %⟨_, hprov_r', _, _, hlay_r', _⟩, Htok_r', Hun_r'⟩
  have hid_eq : ret_id = ret_id' := by rw [hprov_r] at hprov_r'; cases hprov_r'; rfl
  cases hid_eq
  have hlay_eq : ret_sz = ret_sz' ∧ ret_al = ret_al' := by
    rw [hlay_r] at hlay_r'; exact LayoutStrategy.Sized.inj (Option.some.inj hlay_r')
  rcases hlay_eq with ⟨hsz_eq, hal_eq⟩; cases hsz_eq; cases hal_eq
  obtain ⟨_, hgp⟩ := hret_gp
  have hbot_eq : live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty =
      ownValPlace κ γt (stackPlace ret_id ret_ptr.addr) ret_pty .bot := by
    rw [ownValPlace_bot κ hret_res hgp γt (stackPlace ret_id ret_ptr.addr), hret_ty,
      fn_place_widen_none_eq ret_ptr ret_id hprov_r]
  irevert Hun_r'; rw [hbot_eq]; iintro Hun_r'
  have hret_lay : ret_rty.ty.layout? T = some (.Sized ret_sz ret_al) := hret_ty ▸ hlay_r
  have harg_step : ∀ (xs : List (LocalName × ThinPointer (BasicProvenance Unit) × (MrValue × _root_.MiniRust.Ty)))
      (ys : List (AllocId × Address × Size × Align × PolyTyId × ResolvedTy × LLBCVal)),
      ys.length = xs.length →
      (∀ (i : Nat) s loc ptr arg, ys[i]? = some s → xs[i]? = some (loc, ptr, arg) →
        ptr.provenance = some (s.1, ()) ∧ ptr.addr = s.2.1 ∧
        κ.resolvePoly? s.2.2.2.2.1 false 64 = .ok s.2.2.2.2.2.1 ∧
        s.2.2.2.2.2.1.ty.layout? T = some (.Sized s.2.2.1 s.2.2.2.1) ∧
        fr.func.locals.get loc = some s.2.2.2.2.2.1.ty) →
      listSep (live_frame_arg_pts T pc.env fr) xs -∗
      ([∗list] p ∈ ys.zip xs,
        (stackSlotTok T p.1.1 .Stack p.2.2.1.addr p.1.2.2.1 p.1.2.2.2.1 ∗
         live_place_pts T pc.env { ptr := p.2.2.1.widen none, aligned := true } (.own 1) p.2.2.2.1 p.2.2.2.2) -∗
        (stackSlotTok T p.1.1 .Stack p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 ∗
         ownValPlace κ γt (stackPlace p.1.1 p.1.2.1) p.1.2.2.2.2.1 p.1.2.2.2.2.2.2)) -∗
      [∗list] s ∈ ys, stackSlotTok T s.1 .Stack s.2.1 s.2.2.1 s.2.2.2.1 ∗
        ownValPlace κ γt (stackPlace s.1 s.2.1) s.2.2.2.2.1 s.2.2.2.2.2.2 := by
    intro xs; induction xs with
    | nil =>
      intro ys hlen _; cases ys with
      | cons _ _ => simp at hlen
      | nil => iintro _ _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons x xs ih =>
      intro ys hlen hm; cases ys with
      | nil => simp at hlen
      | cons s ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rcases x with ⟨loc, ptr, arg⟩
        have hm0 := hm 0 s loc ptr arg rfl rfl
        rw [List.zip_cons_cons]
        let R_rest : IProp GF := listSep (live_frame_arg_pts T pc.env fr) xs
        change (live_frame_arg_pts T pc.env fr (loc, ptr, arg) ∗ R_rest) -∗ _
        iintro ⟨Harg, Hrest_a⟩ Hc
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hc with ⟨Hc0, Hcrest⟩
        irevert Harg; unfold live_frame_arg_pts; iintro Harg
        icases Harg with ⟨%id_a, %sz_a, %al_a, %cty, %⟨_, hfl_a, _, hprov_a, _, _, hl_a, _⟩, Htok_a, Hpts_a⟩
        have hid_a : id_a = s.1 := by rw [hm0.1] at hprov_a; cases hprov_a; rfl
        subst hid_a
        have hcty : cty = s.2.2.2.2.2.1.ty := Option.some.inj (hfl_a.symm.trans hm0.2.2.2.2)
        subst hcty
        have hszal : sz_a = s.2.2.1 ∧ al_a = s.2.2.2.1 := by
          rw [hl_a] at hm0; cases hm0.2.2.2.1; exact ⟨rfl, rfl⟩
        rcases hszal with ⟨rfl, rfl⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Htok_a Hpts_a Hc0]
        · iapply Hc0; iframe Htok_a Hpts_a
        · iapply (ih ys hlen (fun i s' l' p' a' hs' hx' => hm (i + 1) s' l' p' a' hs' hx')) $$ Hrest_a Hcrest
  have hmatch_xs : ∀ (i : Nat) s loc ptr arg, arg_slots[i]? = some s →
      (fr.func.args.zip (arg_ptrs.zip args))[i]? = some (loc, ptr, arg) →
      ptr.provenance = some (s.1, ()) ∧ ptr.addr = s.2.1 ∧
      κ.resolvePoly? s.2.2.2.2.1 false 64 = .ok s.2.2.2.2.2.1 ∧
      s.2.2.2.2.2.1.ty.layout? T = some (.Sized s.2.2.1 s.2.2.2.1) ∧
      fr.func.locals.get loc = some s.2.2.2.2.2.1.ty := fun i s loc ptr arg hs hx => by
    rw [fn_getElem?_zip] at hx
    cases hf : fr.func.args[i]? with
    | none => simp [hf] at hx
    | some l' =>
      rw [fn_getElem?_zip] at hx
      cases hpt : arg_ptrs[i]? with
      | none => simp [hf, hpt] at hx
      | some p' =>
        cases ha : args[i]? with
        | none => simp [hf, hpt, ha] at hx
        | some a' =>
          simp only [hf, hpt, ha, Option.some.injEq, Prod.mk.injEq] at hx
          rcases hx with ⟨rfl, rfl, rfl⟩
          exact hsl_match i s l' p' a' hs hf hpt ha
  ihave Hslots := harg_step (fr.func.args.zip (arg_ptrs.zip args)) arg_slots hzip_len.symm hmatch_xs $$ Hargs' Hconv
  let retSlot : AllocId × Address × Size × Align × PolyTyId × ResolvedTy × LLBCVal :=
    (ret_id, ret_ptr.addr, ret_sz, ret_al, ret_pty, ret_rty, .bot)
  imod init_register_args_from_map κ γt γf (∅ : RtLocMap GhostSlotVal) (retSlot :: arg_slots)
      (by simpa [retSlot] using hnd_all) (fun _ _ hm => by simp [allocIdsOf] at hm)
      (fun s hs => by rcases List.mem_cons.mp hs with rfl | htl; exact hret_res
                      · obtain ⟨i, hgi⟩ := List.mem_iff_getElem?.mp htl
                        have hlt : i < fr.func.args.length := by rw [← hsl_len]; exact List.getElem?_eq_some_iff.mp hgi |>.1
                        let loc := fr.func.args[i]'hlt
                        have hloc : fr.func.args[i]? = some loc := List.getElem?_eq_getElem hlt
                        let ptr := arg_ptrs[i]'(hf_arg_len ▸ hlt)
                        have hptr : arg_ptrs[i]? = some ptr := List.getElem?_eq_getElem (hf_arg_len ▸ hlt)
                        let arg := args[i]'(harg_len ▸ hf_arg_len ▸ hlt)
                        have harg : args[i]? = some arg := List.getElem?_eq_getElem (harg_len ▸ hf_arg_len ▸ hlt)
                        exact (hsl_match i s loc ptr arg hgi hloc hptr harg).2.2.1)
      (fun s hs => by rcases List.mem_cons.mp hs with rfl | htl; exact hret_lay
                      · obtain ⟨i, hgi⟩ := List.mem_iff_getElem?.mp htl
                        have hlt : i < fr.func.args.length := by rw [← hsl_len]; exact List.getElem?_eq_some_iff.mp hgi |>.1
                        let loc := fr.func.args[i]'hlt
                        have hloc : fr.func.args[i]? = some loc := List.getElem?_eq_getElem hlt
                        let ptr := arg_ptrs[i]'(hf_arg_len ▸ hlt)
                        have hptr : arg_ptrs[i]? = some ptr := List.getElem?_eq_getElem (hf_arg_len ▸ hlt)
                        let arg := args[i]'(harg_len ▸ hf_arg_len ▸ hlt)
                        have harg : args[i]? = some arg := List.getElem?_eq_getElem (harg_len ▸ hf_arg_len ▸ hlt)
                        exact (hsl_match i s loc ptr arg hgi hloc hptr harg).2.2.2.1)
      $$ Hauth Hcells [Htok_r' Hun_r' Hslots] with ⟨Hframe, Howns⟩
  · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Htok_r' Hun_r']; · iframe Htok_r' Hun_r'
    · iexact Hslots
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Howns with ⟨Hown_r, Hown_args⟩
  imodintro; iexists ret_id, ret_sz, ret_al
  isplitr; · ipureintro; exact ⟨hfr_ret, hprov_r, hpos_r, hal_r, hlay_r, hinb_r⟩
  iframe Hframe Hown_r Hown_args

/-- Packaged Phase-2 entry initialization witness constructed from `InitSymDag`, `OwnCallArgs`,
    and `LLBCFrame`, carrying `dynStatRes`, `vals_symB := env₀.vals`, and `CharonFnExtPinInv`. -/
structure InitSymPack (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info) : Type 2 where
  L₀                   : LLBC.Loan → LLBC.Loan
  S₀                   : ShrLoanPin T GF Eff pc
  slotRes₀             : SlotResMap sc.ctx GF
  initOutShrPhysLoans  : List LLBC.Loan
  env₀                 : SymExecEnv sc.ctx
  wit₀                 : CharonStateWit sc γt initRes.state env₀
  henv_io              : env₀.innerOrigin = id
  henv_used            : env₀.usedOrigins = initRes.state.allLoans
  henv_backs           : env₀.backs = initParamBacks sc.ctx initRes
  extShrLoans₀         : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅
  hextShrLoansSub₀     : ∀ ℓ ty, extShrLoans₀[ℓ]? = some ty → ℓ ∈ sc.ext.shrLoans := by
    intro _ _ h; rw [Std.ExtTreeMap.getElem?_empty] at h; cases h
  hvals_symB           : wit₀.vals_symB = env₀.vals
  hL₀_wit              : wit₀.L = L₀
  hS₀_wit              : wit₀.S = S₀
  hsr₀_wit             : wit₀.slotRes = slotRes₀
  hextShrLoans_wit     : wit₀.extShrLoans = extShrLoans₀
  hinit_param          : ∀ (_hinf : inferSigSlots? krate sc.ctx.aliasFuel fd = some initRes.info),
    InitParamEnv krate sc.opaqueAdts sc.ctx sc.sglobSig initRes.state initRes.info
      initRes.paramVals binds.a_args env₀.vals

/-- Build `StaticShrLoanReserve` over `(Ω₀.crateStaticView sc.sglobSig)` using
    `.unmaterialized` entries for crate globals present in `Ω₀.staticLoans`. -/
theorem initSymDag_statRes_build (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω₀ : SymState) (S₀ : ShrLoanPin T GF Eff pc) (L₀ : LLBC.Loan → LLBC.Loan)
    (hnd_sglob : (sc.sglob.entries.map (·.staticLoan)).Nodup)
    (hstat_crate : ∀ ℓ symTy, (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy →
      ∃ eg ∈ sc.sglob.entries, eg.staticLoan = ℓ ∧ eg.symTy = symTy)
    (hL_stat : ∀ ℓ symTy, (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy → L₀ ℓ = ℓ)
    (hS_stat : ∀ ℓ symTy, (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy → S₀.get? ℓ = none) :
    ∃ statRes : StaticShrLoanReserve T GF Eff pc sc.sglob S₀ L₀ γt (Ω₀.crateStaticView sc.sglobSig),
      ⊢@{IProp GF} statRes.inv := by
  let filtered := sc.sglob.entries.filter fun eg =>
    match (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? eg.staticLoan with
    | some ty => ty == eg.symTy
    | none => false
  have hmem_filt : ∀ eg, eg ∈ filtered ↔
      eg ∈ sc.sglob.entries ∧ (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? eg.staticLoan = some eg.symTy := fun eg => by
    dsimp only [filtered]; rw [List.mem_filter]; constructor
    · rintro ⟨hm, heq⟩; refine ⟨hm, ?_⟩
      cases hg : (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? eg.staticLoan with
      | none => simp [hg] at heq
      | some ty => rw [hg] at heq; cases beq_iff_eq.mp heq; rfl
    · rintro ⟨hm, hg⟩; exact ⟨hm, by simp [hg]⟩
  let entries : List (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sc.sglob S₀ γt p.1 p.2) :=
    filtered.attach.map fun ⟨eg, hmem⟩ =>
      ⟨(eg.staticLoan, eg.symTy), StaticShrLoanReserveEntry.unmaterialized eg (hmem_filt eg |>.1 hmem).1 rfl rfl
        (hS_stat eg.staticLoan eg.symTy (hmem_filt eg |>.1 hmem).2)⟩
  have hnd_filt : (filtered.map (·.staticLoan)).Nodup := by
    have hsub : filtered.Sublist sc.sglob.entries := List.filter_sublist
    exact hnd_sglob.sublist (hsub.map _)
  have hnd_ent : (entries.map fun x => x.1.1).Nodup := by
    have hmeq : (entries.map fun x => x.1.1) = (filtered.attach.map Subtype.val).map (·.staticLoan) := by
      simp [entries, List.map_map, Function.comp_def]
    rw [hmeq, List.attach_map_subtype_val]
    exact hnd_filt
  have hin : ∀ x ∈ entries, (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? x.1.1 = some x.1.2 := fun x hx => by
    dsimp only [entries] at hx; rw [List.mem_map] at hx
    rcases hx with ⟨⟨eg, hmem⟩, _, rfl⟩
    exact (hmem_filt eg |>.1 hmem).2
  have hcov : ∀ ℓ symTy, (Ω₀.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy →
      ∃ x ∈ entries, x.1 = (ℓ, symTy) := fun ℓ symTy hs => by
    obtain ⟨eg, hmem, rfl, rfl⟩ := hstat_crate ℓ symTy hs
    have hmf := (hmem_filt eg).mpr ⟨hmem, hs⟩
    exact ⟨⟨(eg.staticLoan, eg.symTy), .unmaterialized eg hmem rfl rfl (hS_stat eg.staticLoan eg.symTy hs)⟩,
      List.mem_map.mpr ⟨⟨eg, hmf⟩, List.mem_attach _ _, rfl⟩, rfl⟩
  refine ⟨{ entries := entries, nodupLoans := hnd_ent, staticL := fun x hx => hL_stat x.1.1 x.1.2 (hin x hx),
            inView := hin, covers := hcov }, ?_⟩
  unfold StaticShrLoanReserve.inv; dsimp only [entries]; rw [BigSepL.bigSepL_map]
  refine fn_bigSepL_of_mem fun ⟨eg, _⟩ _ => by dsimp only [StaticShrLoanReserveEntry.resTok]; itrivial

/-- Cofinite `|==>` version of `init_alloc_dynStatic_pin` for entry initialization without `|={⊤}=>`. -/
theorem init_alloc_dynStatic_pin_bupd (sglob : StaticGlobalEnv T GF Eff pc) (γt : LLBCThreadId)
    (usedPhys : List LLBC.Loan) (b : ShrPlaceBind T GF Eff pc) :
    b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
      |==> ∃ ℓ_phys_fresh : LLBC.Loan,
        ⌜ℓ_phys_fresh ∉ usedPhys ∧ ∀ e ∈ sglob.entries, ℓ_phys_fresh ≠ e.staticLoan⌝ ∗
        hiLoanShrTok b.H_in γt b.q.half ℓ_phys_fresh b.a_hi b.w b.u ∗
        hiLoanShrTok b.H_in γt b.q.half ℓ_phys_fresh b.a_hi b.w b.u := by
  iintro Hshr
  imod (init_alloc_fresh_phys_root_loan_bupd sglob usedPhys b.place) with ⟨%ℓ_phys_fresh, %hfr, #Haddr⟩
  icases (b.H_in.shrHiPlace_half γt b.q b.place b.a_hi b.w b.u).mp $$ Hshr with ⟨Hs1, Hs2⟩
  imodintro; iexists ℓ_phys_fresh
  isplitr; · ipureintro; exact hfr
  isplitl [Hs1]
  · iapply hiLoanShrTok_of_shrHiPlace $$ Haddr Hs1
  · iapply hiLoanShrTok_of_shrHiPlace $$ Haddr Hs2

/-- `[P2-1]` Allocate a **fresh cofinite physical loan `ℓ_phys_fresh ↦addr b.place`** avoiding
    `usedPhys ∪ sc.sglob.entries.map (·.staticLoan)` for a dynamic `&'static T` `ShrPlaceBind`,
    splitting `b.H_in.shrHiPlace` into `b.q.half` (for `DynStaticShrLoanReserveEntry.resTok`) +
    `b.q.half` (for caller read), preventing any collision with crate globals or caller `L`. -/
theorem init_alloc_dynStatic_pin (sglob : StaticGlobalEnv T GF Eff pc) (γt : LLBCThreadId)
    (usedPhys : List LLBC.Loan) (b : ShrPlaceBind T GF Eff pc) :
    b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
      |={⊤}=> ∃ ℓ_phys_fresh : LLBC.Loan,
        ⌜ℓ_phys_fresh ∉ usedPhys ∧ ∀ e ∈ sglob.entries, ℓ_phys_fresh ≠ e.staticLoan⌝ ∗
        hiLoanShrTok b.H_in γt b.q.half ℓ_phys_fresh b.a_hi b.w b.u ∗
        hiLoanShrTok b.H_in γt b.q.half ℓ_phys_fresh b.a_hi b.w b.u :=
  (init_alloc_dynStatic_pin_bupd sglob γt usedPhys b).trans (by iintro H; imod H; imodintro; iexact H)

/-- Concrete builder for `DynStaticShrLoanReserve` covering every dynamic `&'static T`
    shared loan `(ℓ, symTy) ∈ Ω₀.staticLoans` not belonging to `sc.sglobSig`. -/
theorem initSymDag_dynStatRes_build (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω₀ : SymState) (S₀ : ShrLoanPin T GF Eff pc) (L₀ : LLBC.Loan → LLBC.Loan)
    (vals₀ : SymValEnv sc.ctx)
    (dynEntries : List (Σ p : LLBC.Loan × SymTy,
      DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge S₀ L₀ γt vals₀ p.1 p.2))
    (hnd : (dynEntries.map fun x => x.1.1).Nodup)
    (hcov : ∀ ℓ symTy, Ω₀.getStaticLoan? ℓ = some symTy →
      (∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ) →
      ∃ x ∈ dynEntries, x.1 = (ℓ, symTy))
    (hstatUniq : vals₀.StatTypeUniq := by
      first | assumption | (intro _ _ _ h1 _; simp +zetaDelta [SymValEnv.empty] at h1)) :
    let dynStatRes : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S₀ L₀ γt vals₀ Ω₀ :=
      { entries := dynEntries, nodupLoans := hnd, covers := hcov, statUniq := hstatUniq }
    ([∗list] x ∈ dynEntries, x.2.resTok) ⊢@{IProp GF} dynStatRes.inv := by
  intro dynStatRes; exact .rfl

private theorem fn_initSymDag_init_struct {aliasFuel : Nat} {initRes : InitSymResult}
    (hinit : InitSymDag krate fd aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state) :
    (∀ p ∈ initRes.mainAbsIds, ∃ A ∈ initRes.state.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧ (∀ e ∈ initRes.extEntries p.1, e ∈ A.entries)) ∧
    (∀ p ∈ initRes.pipeAbsIds, ∃ A ∈ initRes.state.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧ (∀ e ∈ initRes.extEntriesPipe p.1, e ∈ A.entries)) ∧
    (∀ A ∈ initRes.state.abs, A.canEnd = false → A.id ∈ initResAbsIds initRes) ∧
    (∀ A ∈ initRes.state.abs, ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, A.canEnd = true ∧ e = .symProj σ ty R b) →
      σ ∉ initResExtProjSyms initRes) ∧
    (∀ (F_abs₀ : AbsId → List AbsEntryFrac),
      (∀ p ∈ initRes.mainAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 → A.entries.length = (F_abs₀ A.id).length) →
      (∀ p ∈ initRes.pipeAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 → A.entries.length = (F_abs₀ A.id).length) →
      ∀ A ∈ initRes.state.abs, (F_abs₀ A.id).length = A.entries.length) := by
  rcases initRes with ⟨info, mainPairs, pipePairs, paramVals, A_ext, P_ext, _⟩
  dsimp only at hinit ⊢
  cases hinit with
  | @mk A_out P_out _ extraLocals staticLoans
      hsig hdag hm_k hp_k hall_nd hext hparams hdl hds hextra hscope hst_nd =>
    have hnd_ord := inferSigSlots?_outlivesDagOrder_nodup hsig
    have hord_complete : ∀ r ∈ info.sig.activeRegions, r ∈ info.outlivesDagOrder := fun r hr => by
      simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig
      rcases hsig with ⟨sig, _, heq⟩; subst heq; exact outlivesDagOrder_complete_of_isDag hdag r hr
    have hext_sym : ∀ σ ∈ initResExtProjSyms ⟨info, mainPairs, pipePairs, paramVals, A_ext, P_ext,
        mkInitSymState info mainPairs pipePairs paramVals extraLocals staticLoans
          (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ)⟩,
        AbsMapDag.containsSym A_ext σ ∨ AbsMapDag.containsSym P_ext σ := fun σ hmem => by
      dsimp only [initResExtProjSyms] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · rw [List.mem_flatMap] at h1; rcases h1 with ⟨p, _, hfm⟩
        rw [List.mem_filterMap] at hfm; rcases hfm with ⟨e, he, hs⟩
        refine Or.inl ⟨p.1, e, he, ?_⟩
        cases e <;> simp [AbsProjEntry.symId?, AbsProjEntry.containsSym] at hs ⊢ <;> exact hs.symm
      · rw [List.mem_flatMap] at h2; rcases h2 with ⟨p, _, hfm⟩
        rw [List.mem_filterMap] at hfm; rcases hfm with ⟨e, he, hs⟩
        refine Or.inr ⟨p.1, e, he, ?_⟩
        cases e <;> simp [AbsProjEntry.symId?, AbsProjEntry.containsSym] at hs ⊢ <;> exact hs.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; have hlk := lookupDagAbsId?_mem (hm_k ▸ hnd_ord) hp
      exact ⟨_, buildDagAbsList_mem_main (hm_k ▸ List.mem_map_of_mem hp),
        by dsimp only [Option.getD]; rw [hlk], rfl, List.mem_singleton.mpr rfl, fun e he => List.mem_append_left _ he⟩
    · intro p hp; have hlk := lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp
      have hni : p.1 ∈ info.sig.nestedInnerRegions := hp_k ▸ List.mem_map_of_mem hp
      exact ⟨_, buildDagAbsList_mem_pipe (hord_complete p.1 (info.sig.nestedInnerRegions_subset _ hni)) hni,
        by dsimp only [Option.getD]; rw [hlk], rfl, List.mem_singleton.mpr rfl, fun e he => List.mem_append_left _ he⟩
    · intro A hA _; rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, hni, hA_eq⟩ | ⟨ρ, hρ, hA_eq⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hp_k ▸ hni)
        rw [hA_eq]; dsimp only [Option.getD]; rw [lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp]
        exact List.mem_append_right _ (List.mem_map_of_mem hp)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hm_k ▸ hρ)
        rw [hA_eq]; dsimp only [Option.getD]; rw [lookupDagAbsId?_mem (hm_k ▸ hnd_ord) hp]
        exact List.mem_append_left _ (List.mem_map_of_mem hp)
    · intro A hA e he σ ty R hor hmem
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
      · rcases hor with rfl | ⟨_, hc, _⟩
        · dsimp only at he; rcases List.mem_append.mp he with h1 | h2
          · obtain ⟨_, _, hsp⟩ := (initExternDagList_entry_shapes hext).2 ρ _ h1; cases hsp
          · rw [(projOutputDagList_entry_shapes hparams).1 ρ] at h2; cases h2
        · cases hc
      · rcases hor with rfl | ⟨_, hc, _⟩
        · dsimp only at he; rcases List.mem_append.mp he with h1 | h2
          · rcases (initExternDagList_entry_shapes hext).1 ρ _ h1 with
              ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
          · exact (hds σ (hext_sym σ hmem)).2.1 ⟨ρ, .projLoans σ ty R, h2, by simp [AbsProjEntry.containsSym]⟩
        · cases hc
    · intro F_abs₀ hF_main hF_pipe A hA
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, hni, hA_eq⟩ | ⟨ρ, hρ, hA_eq⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hp_k ▸ hni)
        have hid : A.id = p.2 := by
          rw [hA_eq]; dsimp only [Option.getD]; rw [lookupDagAbsId?_mem (hp_k ▸ info.sig.nestedInnerRegions_nodup) hp]
        exact (hF_pipe p hp A hA hid).symm
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hm_k ▸ hρ)
        have hid : A.id = p.2 := by
          rw [hA_eq]; dsimp only [Option.getD]; rw [lookupDagAbsId?_mem (hm_k ▸ hnd_ord) hp]
        exact (hF_main p hp A hA hid).symm

/-- Assemble `CharonStateInterp` + `CharonFnExtPinInv` at `initRes.state` from `InitSymDag`,
    `OwnStateLedgerCore` 21-conjunct `CharonStateInterpBody`, `initPipeInnerOut`, and `charonExtPinHook`. -/
theorem initSymDag_interp_assemble (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (initRes : InitSymResult)
    {env₀ : SymExecEnv sc.ctx}
    (hinit : InitSymDag krate fd sc.ctx.aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (L₀ : LLBC.Loan → LLBC.Loan) (Γ₀ : SymValTypedEnv T GF Eff pc) (Γ_symB₀ : SymBValEnv)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF) (F_abs₀ : AbsId → List AbsEntryFrac)
    (F_loc₀ : LocalId → BorShrFracMap) (llbcLoc₀ : LocalId → LLBCVal)
    (F_anon₀ : LLBC.Unnamed → BorShrFracMap)
    (llbcAnon₀ : LLBC.Unnamed → LLBCVal) (loanTy?₀ : LLBC.Loan → Option _root_.MiniRust.Ty)
    (extShrLoans₀ : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hextShrLoansSub₀ : ∀ ℓ ty, extShrLoans₀[ℓ]? = some ty → ℓ ∈ sc.ext.shrLoans)
    (ledger₀ : LocalShrLoanLedger T GF Eff pc sc.env L₀ Γ₀ Γ_symB₀ S₀ γt initRes.state F_loc₀ F_anon₀ F_abs₀ [])
    (absLedger₀ : AbsShrLoanLedger T GF Eff pc sc.env L₀ Γ_symB₀ S₀ γt initRes.state F_loc₀ F_anon₀ F_abs₀
      (fun _ => []) [] (CallShrWandsBag.empty S₀ L₀ γt).cancelledFracSym)
    (statRes₀ : StaticShrLoanReserve T GF Eff pc sc.sglob S₀ L₀ γt (initRes.state.crateStaticView sc.sglobSig))
    (dynStatRes₀ : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S₀ L₀ γt env₀.vals initRes.state)
    (localShrSide₀ : LocalShrSidecar T GF Eff pc sc.env γt)
    (absShrSide₀ : AbsShrSidecar T GF Eff pc sc.env γt)
    (initOutShrPhysLoans : List LLBC.Loan)
    (hwf₀ : StateWF krate sc.opaqueAdts sc.ext initRes.state)
    (hcoh₀ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      initRes.state Γ₀ Γ_symB₀ S₀ L₀ env₀ env₀.vals extShrLoans₀)
    (hinj₀ : ExtRootLoanMapInj sc.ext initRes.state sc.sglob L₀)
    (hwire₀ : CharonWireCoherent initRes.state env₀.innerOrigin (initEdgeResCtx sc initRes.state (initPipeInnerOut initRes)))
    (hpin_all₀ : AllShrRefLoansPinned initRes.state Γ_symB₀ S₀ L₀ (ledger₀.entries.map (·.snap)) [])
    (huns₀ : UnsizeReadyInv sc.ctx slotRes₀ L₀ (fun _ => none) initRes.state)
    (hsymb₀ : SymBLeafCoherent sc.env sc.ctx sc.bridge initRes.state Γ₀ Γ_symB₀ env₀.vals env₀)
    (hq_ret₀ : ∀ e ∈ ledger₀.entries, e.q_ret.isSome = true)
    (hlside₀ : localShrSide₀.Covers ledger₀ (some []))
    (haside₀ : absShrSide₀.Covers (absLedger₀.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some []))
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hbacks : env₀.backs = initParamBacks sc.ctx initRes)
    (hio₀ : ∀ ℓ ∈ initRes.state.allLoans, env₀.innerOrigin ℓ ∈ env₀.usedOrigins ∧ ℓ ∈ env₀.usedOrigins)
    (hcoh_slot₀ : ProjSlotTyCoherent initRes.state)
    (hmut₀ : MutLoanSlotTyCoherent sc.env L₀ (fun _ => none) initRes.state)
    (hsr₀ : SlotResEraseCoherent sc.ctx slotRes₀ L₀ (fun _ => none) (· ∈ initRes.state.allLoans))
    (hF_main_len : ∀ p ∈ initRes.mainAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 → A.entries.length = (F_abs₀ A.id).length)
    (hF_pipe_len : ∀ p ∈ initRes.pipeAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 → A.entries.length = (F_abs₀ A.id).length)
    (hF_noPark : ∀ A ∈ initRes.state.abs, ∀ f ∈ F_abs₀ A.id, f ≠ .parked)
    (hMainRelay : ∀ p ∈ initRes.mainAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 →
      ∀ q ∈ (A.entries.filterMap (inSlotKeyOfEntry? p.1)).zip ((initRes.extEntries p.1).filterMap (outSlotKeyOfEntry? p.1)),
        ∀ (m_in acc : SlotValMap sc.ctx) (a : sc.ctx.carrier q.1.2) (hte : q.1.2 = q.2.2),
          m_in.getTyped? q.1.1 q.1.2 = some a →
          SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.1.1 q.1.2 m_in ⊢@{IProp GF}
            SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.2.1 q.2.2
              (acc.insert q.2.1 q.2.2 (cast (congrArg sc.ctx.carrier hte) a)))
    (hPipeRelay : ∀ p ∈ initRes.pipeAbsIds, ∀ A ∈ initRes.state.abs, A.id = p.2 →
      let outTargets := (initRes.info.sig.inputs.zip initRes.paramVals).flatMap fun (t, v) => nestedParamPipeSlots p.1 t v
      let outWires := outTargets.map fun (ℓ_out, τ_out) => (BackSlotKey.loanInner ℓ_out p.1, τ_out)
      ∀ q ∈ ((initRes.extEntriesPipe p.1).filterMap (inSlotKeyOfEntry? p.1)).zip outWires,
        ∀ (m_in acc : SlotValMap sc.ctx) (a : sc.ctx.carrier q.1.2) (hte : q.1.2 = q.2.2),
          m_in.getTyped? q.1.1 q.1.2 = some a →
          SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.1.1 q.1.2 m_in ⊢@{IProp GF}
            SlotResEntry sc.env sc.ctx sc.bridge L₀ γt slotRes₀ (fun _ => none) q.2.1 q.2.2
              (acc.insert q.2.1 q.2.2 (cast (congrArg sc.ctx.carrier hte) a)))
    (hanons_empty : initRes.state.anons = ∅)
    (hbdp_empty : initRes.state.allBoxDerefPtrPlaces = [])
    (hextMutL : ∀ ℓ ∈ sc.ext.mutLoans, L₀ ℓ = L₀ ℓ)
    (hextShrOutPins : ∀ ℓ_p ∈ initOutShrPhysLoans, S₀.get? ℓ_p = S₀.get? ℓ_p)
    (hextShrOne : ∀ p ∈ initRes.mainAbsIds, ∀ ℓ τ, .borrowShr ℓ τ ∈ initRes.extEntries p.1 →
      ∃ A ∈ initRes.state.abs, A.id = p.2 ∧ (.borrowShr ℓ τ, .shr 1) ∈ A.entries.zip (F_abs₀ A.id))
    (hinitOutShr : ∀ ℓ_p ∈ initOutShrPhysLoans,
      ∃ ℓ_now snap A, A ∈ initRes.state.abs ∧ A.id ∈ initResAbsIds initRes ∧
        .loanShr ℓ_now snap ∈ A.entries ∧ L₀ ℓ_now = ℓ_p)
    (hinitOutNotCallRet : ∀ ℓ_p ∈ initOutShrPhysLoans, ∀ pin,
      S₀.get? ℓ_p = some pin → pin.isCallRetHi = false := by intro _ h; cases h) :
    let wit₀ : CharonStateWit sc γt initRes.state env₀ :=
      { L := L₀, Γ := Γ₀, Γ_symB := Γ_symB₀, vals_symB := env₀.vals
        S := S₀, anonTy? := fun _ => none, F_loc := F_loc₀, F_anon := F_anon₀, F_abs := F_abs₀
        complSyms := [], llbcLoc := llbcLoc₀, llbcAnon := llbcAnon₀
        slotRes := slotRes₀, U := fun _ => none,
        ectx := initEdgeResCtx sc initRes.state (initPipeInnerOut initRes)
        edges := [], shrReqs := fun _ => [], loanTy? := loanTy?₀
        ledger := ledger₀, absLedger := absLedger₀, statRes := statRes₀, dynStatRes := dynStatRes₀
        extShrRetired := [], localShrSide := localShrSide₀, absShrSide := absShrSide₀,
        extShrLoans := extShrLoans₀, extShrLoansSub := hextShrLoansSub₀ }
    let hook := charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
    sc.sglob.inv ∗
    OwnLocalSlots sc.env L₀ Γ₀ Γ_symB₀ S₀ γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc₀ sc.dropRoot? llbcLoc₀ initRes.state ∗
    InterpAbsShrDagEager sc.env L₀ Γ₀ Γ_symB₀ S₀ γt (fun _ => []) F_abs₀ initRes.state ∗
    ledger₀.inv ∗ absLedger₀.inv ∗ statRes₀.inv ∗ dynStatRes₀.inv ∗
    LoanPlaceBounds T loanTy?₀ ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr initRes.state env₀ hook ∗
      ⌜CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans initRes.state env₀ wit₀⌝ := by
  intro wit₀ hook
  have hdag₀ := initSymDag_build_interpAbsDag sc γt initRes hinit L₀ Γ₀ Γ_symB₀ S₀ slotRes₀ F_abs₀
    hEnv hbacks hio₀ hcoh_slot₀ hmut₀ hsr₀ hF_main_len hF_pipe_len hMainRelay hPipeRelay
  have hinit_st := fn_initSymDag_init_struct hinit
  obtain ⟨hm_k, hsh_m, hsh_p, hmut_m, hshr_m, hshr_in_m, hp_in_m⟩ := fn_initSymDag_ext_shapes hinit hwf₀
  have hnd_ids := fn_initSymDag_abs_ids_nodup hinit
  have hpin₀ : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans initRes.state env₀ wit₀ :=
    { mainKeysEq := hm_k, extMainEntryShapes := hsh_m, extPipeEntryShapes := hsh_p
      extMutLoansMem := hmut_m, extShrLoansMem := hshr_m, extShrLoansInMain := hshr_in_m, extPipeSymsInMain := hp_in_m
      initOutShrNotCallRet := hinitOutNotCallRet
      extMutL := hextMutL, extShrL := fun _ _ => rfl, staticSub := fun ℓ ty hst => ⟨hst, rfl⟩
      extShrPin := fun ℓ hℓ => ⟨rfl, by
        obtain ⟨A, hA, _, hbs⟩ := hwf₀.countingWF.shrBacked.extShrInNonEndAbs ℓ hℓ
        obtain ⟨e, he, hcb⟩ := List.any_eq_true.mp hbs
        exact hpin_all₀.2.2.1 A hA e he ℓ (Or.inr hcb)⟩
      extMutSlotRes := fun _ _ => rfl, extMutUNone := fun _ _ _ _ _ _ _ _ _ => rfl
      extProjSlotRes := fun _ _ _ => rfl
      initMainAlive := fun p hp => let ⟨A, hA, hid, hc, hr, hsub⟩ := hinit_st.1 p hp
        ⟨A, hA, hid, hc, hr, fun e he => Or.inl (hsub e he)⟩
      initPipeAlive := fun p hp => let ⟨A, hA, hid, hc, hr, hsub⟩ := hinit_st.2.1 p hp
        ⟨A, hA, hid, hc, hr, fun e he _ => hsub e he⟩
      nonEndOnlyInit := hinit_st.2.2.1, nonEndAbsUnique := fun A _ _ => fn_uniqueAbsAt_of_nodup hnd_ids A.id
      noInitEdges := fun _ h => (by cases h), noInitEdgeRes := fun _ _ _ _ => .rfl
      extShrRetiredPin := fun _ h => (by cases h), initShrReqsEmpty := fun _ _ => rfl
      initExtShrFracOne := hextShrOne
      initOutShrAliveOrRetired := fun ℓ_p hm =>
        let ⟨ℓ_now, snap, A, hA, hid, he, hLp⟩ := hinitOutShr ℓ_p hm
        Or.inl ⟨ℓ_now, snap, A, hA, hid, he, hLp, hextShrOutPins ℓ_p hm, by
          obtain ⟨ent, _, hr⟩ := absLedger₀.covers ℓ_now ⟨A, hA, snap, he⟩
          rw [← hLp, ← hr, ent.hL, ent.hS]; rfl⟩
      noExtProjLoans := hinit_st.2.2.2.1 }
  have hsymBF₀ : CallShrWandsBag.symBFreeCoherent Γ_symB₀ Γ_symB₀ (CallShrWandsBag.empty S₀ L₀ γt) :=
    ⟨rfl, .nil, fun _ => ⟨fun _ => rfl, fun _ h => by cases h⟩⟩
  have hfAbsF₀ : CallShrWandsBag.fAbsFreeCoherent initRes.state F_abs₀ F_abs₀ (CallShrWandsBag.empty S₀ L₀ γt) :=
    CallShrWandsBag.fAbsFreeCoherent_empty initRes.state F_abs₀
      (hinit_st.2.2.2.2 F_abs₀ hF_main_len hF_pipe_len) hF_noPark
  have han_nil : initRes.state.anons.toList = [] := by rw [hanons_empty]; rfl
  iintro ⟨#Hsglob, Hloc, HshrDag, Hled, HabsLed, Hstat, Hdyn, #Hlb⟩
  isplitl [Hloc HshrDag Hled HabsLed Hstat Hdyn]
  · iapply (CharonStateInterp_intro wit₀)
    unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwf₀
    isplitr; · ipureintro; exact hcoh₀
    isplitr; · ipureintro; exact hinj₀
    isplitr; · ipureintro; exact ⟨hwire₀, hpin_all₀, huns₀, hsymb₀, hq_ret₀, hlside₀, haside₀, hsymBF₀, hfAbsF₀, hpin₀⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc]; · iexact Hloc
    isplitl []; · unfold OwnAnonSlots; rw [han_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl []; · unfold OwnAnonPolyVals; rw [han_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl []; · unfold AnonMutPayloads; rw [han_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitr
    · unfold BoxDerefPtrCoherence
      isplitr; · ipureintro; intro bp hbp; rw [hbdp_empty] at hbp; cases hbp
      · rw [hbdp_empty]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    isplitl []; · iapply hdag₀
    isplitl [HshrDag]; · iexact HshrDag
    isplitl []; · iapply (CallShrWandsBag.empty_inv S₀ L₀ γt).2; itrivial
    isplitl [Hled]; · iexact Hled
    isplitl [HabsLed]; · iexact HabsLed
    isplitl [Hstat]; · iexact Hstat
    isplitl [Hdyn]; · iexact Hdyn
    isplitl []; · iapply (ComplSymsTokBag_nil sc.env.krate L₀ Γ_symB₀ S₀ γt).mpr; itrivial
    isplitr; · iexact Hlb
    · unfold CharonExtRetInv EdgeResCtx.spWireInv; dsimp only [wit₀, initEdgeResCtx]
      isplitr <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
  · ipureintro; exact hpin₀

/-- Entry decomposition witness bundling `(pack, hpin)` inside `|==>` (`[P1-4]`) and the
    `LUpd1` builder from `sc.sglob.inv`, `OwnCallArgs`, empty `frameMapAuth γf ∅`,
    `live_frame_ret_pts`, and `live_frame_args_pts` into `AstEntryFrame` (`Ω_rt`) +
    single-witness `CharonStateInterpBody` wired with `charonExtPinHook`. -/
structure InitArgDecompSpec (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (γf : GName) (fr : StackFrame (BasicMem T)) (F_mask : CoPset) (callee_ret_ty : _root_.MiniRust.Ty)
    (initRes : InitSymResult) (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (pinBindsInv : (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ => iprop(emp)) : Type 2 where
  interp_of_entry :
    sc.sglob.inv ∗
    OwnCallArgs sc.env sc.ctx sc.bridge opaqueSpec binds γt args ∗
    frameMapAuth (GF := GF) γf (∅ : RtLocMap GhostSlotVal) ∗
    ownFrameCells sc.env.hκ.toInstCtx γt (∅ : RtLocMap GhostSlotVal) ∗
    live_frame_ret_pts T pc.env fr (fr.locals.get fr.func.ret |>.getD default) callee_ret_ty ∗
    live_frame_args_pts T pc.env fr fr.func.args (fr.func.args.filterMap fr.locals.get) args ⊢@{IProp GF}
      |==> ∃ (Ω_rt : RtLocMap GhostSlotVal) (pack : InitSymPack sc γt initRes binds),
        ⌜CharonFnExtPinInv sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀
            pack.initOutShrPhysLoans initRes.state pack.env₀ pack.wit₀⌝ ∗
        frameMapAuth (GF := GF) γf Ω_rt ∗
        ownFrameCells sc.env.hκ.toInstCtx γt Ω_rt ∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ F_mask
          (iprop(CharonStateInterpBody sc γt γf fr initRes.state pack.env₀ pack.wit₀
              (charonExtPinHook sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans) ∗
            pinBindsInv pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans))

/-- Initialize `AstEntryFrame` (`Ω_rt`) + single-witness `CharonStateInterp ... (charonExtPinHook ...)`
    + `CharonFnExtPinInv` from `InitSymDag` (`M64_init`, `[P2-B1]` parameterized by `callee_ret_ty`,
    with `[P1-4]` allocating `pack` inside `|==>`). -/
theorem initSymDag_stateInterp_init
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (F_mask : CoPset) (callee_ret_ty : _root_.MiniRust.Ty)
    (initRes : InitSymResult)
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (pinBindsInv : (LLBC.Loan → LLBC.Loan) → ShrLoanPin T GF Eff pc → SlotResMap sc.ctx GF →
      List LLBC.Loan → IProp GF := fun _ _ _ _ => iprop(emp))
    (_hinit : InitSymDag krate fd sc.ctx.aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (_hext_sc : sc.ext = ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe)
    (_hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hdecomp : InitArgDecompSpec sc γt γf fr F_mask callee_ret_ty initRes binds args opaqueSpec pinBindsInv) :
    sc.sglob.inv ∗
    OwnCallArgs sc.env sc.ctx sc.bridge opaqueSpec binds γt args ∗
    frameMapAuth (GF := GF) γf (∅ : RtLocMap GhostSlotVal) ∗
    ownFrameCells sc.env.hκ.toInstCtx γt (∅ : RtLocMap GhostSlotVal) ∗
    live_frame_ret_pts T pc.env fr (fr.locals.get fr.func.ret |>.getD default) callee_ret_ty ∗
    live_frame_args_pts T pc.env fr fr.func.args (fr.func.args.filterMap fr.locals.get) args ⊢@{IProp GF}
      |==> ∃ (Ω_rt : RtLocMap GhostSlotVal) (pack : InitSymPack sc γt initRes binds),
        frameMapAuth (GF := GF) γf Ω_rt ∗
        ownFrameCells sc.env.hκ.toInstCtx γt Ω_rt ∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ F_mask
          (iprop(CharonStateInterp sc γt γf fr initRes.state pack.env₀
              (charonExtPinHook sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀
                pack.initOutShrPhysLoans) ∗
            ⌜CharonFnExtPinInv sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀
              pack.initOutShrPhysLoans initRes.state pack.env₀ pack.wit₀⌝ ∗
            pinBindsInv pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans)) := by
  iintro H
  imod hdecomp.interp_of_entry $$ H with ⟨%Ω_rt, %pack, %hpin, Hauth, Hcells, Hupd⟩
  imodintro
  iexists Ω_rt, pack; iframe Hauth Hcells
  iapply (LUpd_mono sc.env.hκ.toInstCtx γt γf) $$ [] Hupd
  iintro ⟨Hbody, HpinBinds⟩
  isplitl [Hbody]
  · iapply (CharonStateInterp_intro pack.wit₀); iexact Hbody
  isplitr [HpinBinds]
  · ipureintro; exact hpin
  · iexact HpinBinds

end InitSymDagEntryFull


/-! ## Section 3: `FinalSymDag` Exit Extraction, Synthesis, & `fnSound_initAndFinal` (`M64_exit`) -/

section FinalSymDagExit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Build `DagWirePreds` at `FinalSymDag` linking `pipeOutWire` directly into `mainInWire`. -/
noncomputable def finalDagWirePreds (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (m_pipeOut : RegionVar → SlotValMap sc.ctx) : DagWirePreds T GF Eff pc sc.ctx where
  mainInWire  := fun ρ _ τ a =>
    iprop(∃ k_src : BackSlotKey,
      ⌜(m_pipeOut ρ).getTyped? k_src τ = some a⌝ ∗
      SlotResEntry sc.env sc.ctx sc.bridge L γt slotRes U k_src τ (m_pipeOut ρ))
  mainOutWire := fun _ _ _ _ => iprop(emp)
  pipeInWire  := fun _ _ _ _ => iprop(emp)
  pipeOutWire := fun ρ _ τ a =>
    iprop(∃ k_src : BackSlotKey,
      ⌜(m_pipeOut ρ).getTyped? k_src τ = some a⌝ ∗
      SlotResEntry sc.env sc.ctx sc.bridge L γt slotRes U k_src τ (m_pipeOut ρ))
  nestedInTicket  := fun _ _ _ _ => iprop(emp)
  nestedOutTicket := fun _ _ _ _ => iprop(emp)

private theorem fn_finalSymDag_getLocal0 {krate : Crate} {initRes : InitSymResult}
    {Ω_end : SymState} {opaqueAdts : List TypeDeclId} {Ω_fin : SymState} {contract : FinalSymContract}
    (hfin : FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract) :
    Ω_end.getLocal? 0 = some (.live contract.retVal) := by
  cases hfin with | @mk _ _ _ _ _ _ _ _ _ _ _ hrl _ _ _ _ _ _ _ _ _ _ _ _ _ _ hce => rw [hce]; exact hrl

/-- Single-witness `CharonStateInterp_extPin_elim` unpacker at `Ω_end` wired directly to
    `charonExtPinHook` alongside `FinalSymDag.exitFacts`, recovering the exact same `wit`'s
    `hpin : CharonFnExtPinInv ... wit`, `wit.dynStatRes.inv`, `wit.absLedger.inv`,
    `wit.statRes.inv`, and `wit.extShrRetired` (eliminating `wit₁ ≠ wit₂`). -/
theorem finalSymDag_unpack_stateInterp
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (initRes : InitSymResult)
    (L₀ : LLBC.Loan → LLBC.Loan) (S₀ : ShrLoanPin T GF Eff pc)
    (slotRes₀ : SlotResMap sc.ctx GF) (initOutShrPhysLoans : List LLBC.Loan)
    {Ω_end Ω_fin : SymState} {contract : FinalSymContract} {env_end : SymExecEnv sc.ctx}
    (hfin : FinalSymDag krate initRes Ω_end sc.opaqueAdts Ω_fin contract) :
    CharonStateInterp sc γt γf fr Ω_end env_end
        (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) ⊢@{IProp GF}
      ∃ wit : CharonStateWit sc γt Ω_end env_end,
        ⌜CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit ∧
          StateWF krate sc.opaqueAdts sc.ext Ω_end ∧
          SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
            Ω_end wit.Γ wit.Γ_symB wit.S wit.L env_end wit.vals_symB wit.extShrLoans ∧
          ExtRootLoanMapInj sc.ext Ω_end sc.sglob wit.L ∧
          CharonWireCoherent Ω_end env_end.innerOrigin wit.ectx ∧
          SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_end wit.Γ wit.Γ_symB wit.vals_symB env_end ∧
          CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
          CallShrWandsBag.fAbsFreeCoherent Ω_end wit.F_abs wit.F_abs_free wit.callShrBag ∧
          ValWF krate false contract.retVal false ∧
          contract.retVal.isOwnedReturned = true ∧
          Ω_end.getLocal? 0 = some (.live contract.retVal) ∧
          (∀ A ∈ Ω_fin.abs, A.canEnd = false)⌝ ∗
        sc.sglob.inv ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_end ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω_end ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_end env_end ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end ∗
        wit.callShrBag.inv ∗
        wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
        LoanPlaceBounds T wit.loanTy? ∗
        ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) := by
  refine CharonStateInterp_extPin_elim sc γt γf fr Ω_end env_end
    (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) fun wit hpin => ?_
  unfold CharonStateInterpBody CharonExtRetInv
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, _, _, hsymb, _, _, _, hsymBF, hfAbsF, _⟩,
    #Hsglob, Hloc, Han, _, _, _, Hdag, Hshr, Hbag, Hled, HabsLed, Hstat, Hdyn, _, #Hlb, ⟨Hret, _⟩⟩
  have hex := FinalSymDag.exitFacts hwf hfin
  iexists wit
  isplitr
  · ipureintro
    exact ⟨hpin, hwf, hcoh, hinj, hwire, hsymb, hsymBF, hfAbsF, hex.1, hex.2.1, fn_finalSymDag_getLocal0 hfin, hex.2.2.2.2.2.2.2.2⟩
  iframe Hsglob Hloc Han Hdag Hshr Hbag Hled HabsLed Hstat Hdyn Hlb Hret

/-- Symbolic-loan-indexed optional pin-token bucket (`[P1-3]`) indexed by symbolic root `ℓ_r`
    so extraction/deposit never requires `L`-injectivity across `Ω_end.abs`. -/
private noncomputable def fnSymOptPinTok
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_r : LLBC.Loan) (r : Rat) : IProp GF :=
  if h : 0 < r then
    match S.get? (L ℓ_r) with
    | some pin => pin.tokOf γt ⟨r, h⟩ (L ℓ_r)
    | none => iprop(⌜False⌝)
  else iprop(emp)

private theorem fn_symOptPinTok_zero (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ_r : LLBC.Loan) :
    fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r 0 ⊣⊢@{IProp GF} emp := by
  unfold fnSymOptPinTok
  have hn : ¬ (0 < (0 : Rat)) := by decide
  simp only [hn, ↓reduceDIte]
  exact .rfl

private theorem fn_symOptPinTok_add (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ_r : LLBC.Loan) {r₁ r₂ : Rat} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) :
    fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r r₁ ∗
    fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r r₂ ⊢@{IProp GF}
      fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (r₁ + r₂) := by
  by_cases hp1 : 0 < r₁ <;> by_cases hp2 : 0 < r₂
  · have hp12 : 0 < r₁ + r₂ := by grind
    unfold fnSymOptPinTok
    simp only [hp1, hp2, hp12, ↓reduceDIte]
    cases S.get? (L ℓ_r) with
    | none => iintro ⟨%hf, _⟩; cases hf
    | some pin =>
      have hqeq : (⟨r₁, hp1⟩ : Qp) + ⟨r₂, hp2⟩ = ⟨r₁ + r₂, hp12⟩ := Subtype.ext rfl
      rw [← hqeq]
      exact (pin.instFractionalTokOf γt (L ℓ_r)).fractional ⟨r₁, hp1⟩ ⟨r₂, hp2⟩ |>.2
  · have hz2 : r₂ = 0 := by grind
    subst hz2; simp only [Rat.add_zero]; iintro ⟨H1, _⟩; iexact H1
  · have hz1 : r₁ = 0 := by grind
    subst hz1; simp only [Rat.zero_add]; iintro ⟨_, H2⟩; iexact H2
  · have hz1 : r₁ = 0 := by grind
    have hz2 : r₂ = 0 := by grind
    subst hz1 hz2; simp only [Rat.add_zero]
    iintro _; iapply (fn_symOptPinTok_zero L S γt ℓ_r).2; itrivial

private theorem fn_symOptPinToks_empty (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (r : LLBC.Loan → Rat) :
    ∀ ℓs : List LLBC.Loan, (∀ ℓ_r ∈ ℓs, r ℓ_r = 0) →
      iprop(emp) ⊢@{IProp GF} ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (r ℓ_r))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_r :: rest, hr => by
    iintro _
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · rw [hr ℓ_r (.head _)]; iapply (fn_symOptPinTok_zero L S γt ℓ_r).2; itrivial
    · iapply (fn_symOptPinToks_empty L S γt r rest (fun x hx => hr x (.tail _ hx))); itrivial

private theorem fn_symOptPinToks_add (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (r₁ r₂ : LLBC.Loan → Rat) (hr1 : ∀ ℓ_r, 0 ≤ r₁ ℓ_r) (hr2 : ∀ ℓ_r, 0 ≤ r₂ ℓ_r) :
    ∀ ℓs : List LLBC.Loan,
      ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (r₁ ℓ_r)) ∗
      ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (r₂ ℓ_r)) ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (r₁ ℓ_r + r₂ ℓ_r))
  | [] => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_r :: rest => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨H2h, H2t⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H1h H2h]
    · iapply (fn_symOptPinTok_add L S γt ℓ_r (hr1 ℓ_r) (hr2 ℓ_r)); iframe H1h H2h
    · iapply (fn_symOptPinToks_add L S γt r₁ r₂ hr1 hr2 rest); iframe H1t H2t

private theorem fn_symOptPinToks_extract_single (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ_t : LLBC.Loan) (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp)
    (hpin : S.get? (L ℓ_t) = some pin) :
    ∀ ℓs : List LLBC.Loan, ℓs.Nodup →
      pin.tokOf γt q (L ℓ_t) ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (if ℓ_t == ℓ_r then q.val else 0))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_r :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases heq : ℓ_t = ℓ_r
    · subst heq
      iintro Htok
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Htok]
      · simp only [beq_self_eq_true, ↓reduceIte]
        unfold fnSymOptPinTok
        have hpos : 0 < q.val := q.2
        simp only [hpos, ↓reduceDIte, hpin]
        iexact Htok
      · iapply (fn_symOptPinToks_empty L S γt _ rest fun x hx => by
          have hne : (ℓ_t == x) = false := beq_false_of_ne fun h => hnd.1 (h ▸ hx)
          simp [hne])
        itrivial
    · iintro Htok
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []
      · have hne : (ℓ_t == ℓ_r) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        iapply (fn_symOptPinTok_zero L S γt ℓ_r).2; itrivial
      · iapply (fn_symOptPinToks_extract_single L S γt ℓ_t pin q hpin rest hnd.2); iexact Htok

private theorem fn_symOptPinToks_congr_fn (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓs : List LLBC.Loan) (f g : LLBC.Loan → Rat) (h : ∀ ℓ_r, f ℓ_r = g ℓ_r) :
    iprop([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (f ℓ_r)) =
      iprop([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (g ℓ_r)) :=
  congrArg (fun fn : LLBC.Loan → Rat =>
    iprop([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (fn ℓ_r)))
    (funext h)

private theorem fn_valShrFracSumList_nonneg (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal) (F : BorShrFracMap), 0 ≤ valShrFracSumList ownsSnap L F ℓ_p k fs
  | _, [], _ => by rw [valShrFracSumList.eq_def]; exact Rat.le_refl
  | k, f :: fs, F => by
    rw [valShrFracSumList.eq_def]
    exact Rat.add_nonneg (valShrFracSum_nonneg ownsSnap L ℓ_p (F.atIdx k) f)
      (fn_valShrFracSumList_nonneg ownsSnap L ℓ_p (k + 1) fs F)

private theorem fn_valSymBShrFracSum_eq_zero_of_dagHasSymB_false (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, v.dagHasSymB = false → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 := by
  intro v; induction v using SymVal.ind with
  | symB _ _ => intro hd; simp [SymVal.dagHasSymB] at hd
  | loanShr _ snap ih =>
    intro hd; simp only [SymVal.dagHasSymB] at hd
    rw [valSymBShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih hd
  | box inner ih =>
    intro hd; simp only [SymVal.dagHasSymB] at hd; rw [valSymBShrFracSum.eq_def]; exact ih hd
  | borrowMut _ inner ih =>
    intro hd; simp only [SymVal.dagHasSymB] at hd; rw [valSymBShrFracSum.eq_def]; exact ih hd
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hd
    simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd
    rw [valSymBShrFracSum.eq_def]; dsimp only
    suffices haux : ∀ gs : List SymVal, (∀ g ∈ gs, g.dagHasSymB = false) →
        (∀ g ∈ gs, g.dagHasSymB = false → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys g = 0) →
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs = 0 from
      haux fs (fun g hg => hd ⟨g, hg⟩) ih
    intro gs; induction gs with
    | nil => intro _ _; rw [valSymBShrFracSumList.eq_def]
    | cons g gs ihg =>
      intro hg hi; rw [valSymBShrFracSumList.eq_def]; dsimp only
      rw [hi g (.head _) (hg g (.head _)), ihg (fun z hz => hg z (.tail _ hz)) (fun z hz => hi z (.tail _ hz)), Rat.add_zero]
  | _ => intro _; rw [valSymBShrFracSum.eq_def]

private theorem fn_valShrFracSum_empty_eq_zero_of_noLoans (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (F : BorShrFracMap),
      v.hasLoans = false → (∀ p ℓ, F.get? p ℓ = none) → valShrFracSum ownsSnap L F ℓ_phys v = 0 := by
  intro v; induction v using SymVal.ind with
  | loanMut _ _ | loanShr _ _ => intro _ hl; simp [SymVal.hasLoans] at hl
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    intro F _ hF; rw [valShrFracSum.eq_def]; dsimp only; split <;> simp [hF [] ℓ, optQpVal]
  | box inner ih | borrowMut _ inner ih =>
    intro F hl hF; simp only [SymVal.hasLoans] at hl
    rw [valShrFracSum.eq_def]; exact ih F.atInner hl (fun p ℓ => hF (0 :: p) ℓ)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro F hl hF
    simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl
    rw [valShrFracSum.eq_def]; dsimp only
    suffices haux : ∀ (k : Nat) (gs : List SymVal) (F₀ : BorShrFracMap),
        (∀ g ∈ gs, g.hasLoans = false) → (∀ p ℓ, F₀.get? p ℓ = none) →
        (∀ g ∈ gs, ∀ F', g.hasLoans = false → (∀ p ℓ, F'.get? p ℓ = none) → valShrFracSum ownsSnap L F' ℓ_phys g = 0) →
        valShrFracSumList ownsSnap L F₀ ℓ_phys k gs = 0 from
      haux 0 fs F (fun g hg => hl ⟨g, hg⟩) hF ih
    intro k gs; induction gs generalizing k with
    | nil => intro _ _ _ _; rw [valShrFracSumList.eq_def]
    | cons g gs ihg =>
      intro F₀ hg hF₀ hi; rw [valShrFracSumList.eq_def]; dsimp only
      have h1 : valShrFracSum ownsSnap L (F₀.atIdx k) ℓ_phys g = 0 :=
        hi g (.head _) (F₀.atIdx k) (hg g (.head _)) (fun p ℓ => hF₀ (k :: p) ℓ)
      have h2 := ihg (k + 1) F₀ (fun z hz => hg z (.tail _ hz)) hF₀ (fun z hz => hi z (.tail _ hz))
      rw [h1, h2, Rat.add_zero]
  | _ => intro _ _ _; rw [valShrFracSum.eq_def]

/-- `[P1-3]` Clean non-return `OwnValLoanFrac` extraction: proves `v_llbc.hasNoLoans = true`
    AND extracts all `.borrowShr` pin tokens summed by `valShrFracSum ... id F ℓ_r v_sym`
    over any `.Nodup` symbolic loan list `ℓs`. -/
theorem ownValLoanFrac_clean_extract_symPinToks
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
    ∀ (v_sym : SymVal) (τ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v_sym.hasLoans = false → v_sym.hasMutOrResBorrows = false →
      v_sym.dagHasSymB = false → ValWF krate false v_sym true →
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
        ⌜v_llbc.hasNoLoans = true⌝ ∗
        ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
          (valShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id F ℓ_r v_sym)) := by
  have hzero_tail : ∀ v_sym F,
      (∀ ℓ_r, valShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id F ℓ_r v_sym = 0) →
      ∀ v_llbc : LLBCVal, ⌜v_llbc.hasNoLoans = true⌝ ⊢@{IProp GF}
        ⌜v_llbc.hasNoLoans = true⌝ ∗
        ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
          (valShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id F ℓ_r v_sym)) := fun v_sym F hz v_llbc => by
    iintro %hn; isplitr; · ipureintro; exact hn
    iapply (fn_symOptPinToks_empty L S γt _ ℓs fun ℓ_r _ => hz ℓ_r); itrivial
  have hcore : ∀ (v_sym : SymVal) (τ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v_sym.hasLoans = false → v_sym.hasMutOrResBorrows = false →
      v_sym.dagHasSymB = false → ValWF krate false v_sym true →
      ownValLoanFracCore env L Γ Γ_symB S γt true F v_sym τ v_llbc ⊢@{IProp GF}
        ⌜v_llbc.hasNoLoans = true⌝ ∗
        ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
          (valShrFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) id F ℓ_r v_sym)) := by
    intro v_sym; induction v_sym using SymVal.ind with
    | bot _ =>
      intro τ F v_llbc _ _ _ _; rw [ownValLoanFracCore.eq_def]
      refine .trans (by iintro %h; subst h; ipureintro; rfl) (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
    | loanMut _ _ => intro _ _ _ hl; simp [SymVal.hasLoans] at hl
    | loanShr _ _ => intro _ _ _ hl; simp [SymVal.hasLoans] at hl
    | borrowMut _ _ => intro _ _ _ _ hm; simp [SymVal.hasMutOrResBorrows] at hm
    | borrowRes _ _ => intro _ _ _ _ hm; simp [SymVal.hasMutOrResBorrows] at hm
    | symB _ _ => intro _ _ _ _ _ hd; simp [SymVal.dagHasSymB] at hd
    | ignored _ => intro _ _ _ _ _ _ hwf; simp at hwf
    | sym σ _ =>
      intro τ F v_llbc _ _ _ _
      rw [ownValLoanFracCore.eq_def]; dsimp only
      cases env.resolve? τ with
      | none => iintro %hf; exact False.elim hf
      | some H_τ =>
        refine .trans ?_ (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
        iintro ⟨%a, _, Hrel⟩; iapply H_τ.ownRel_hasNoLoans γt a v_llbc; iexact Hrel
    | bool b =>
      intro τ F v_llbc _ _ _ _
      refine .trans ?_ (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.bool b) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | scalar s => cases s with | Bool => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | int it n =>
      intro τ F v_llbc _ _ _ _
      refine .trans ?_ (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.int it n) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | scalar s => cases s with | Integer _ => rw [ownValLoanFracCore.eq_def]; iintro %⟨_, h⟩; subst h; ipureintro; rfl | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | char c =>
      intro τ F v_llbc _ _ _ _
      refine .trans ?_ (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.char c) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | scalar s => cases s with | Char => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | fnDef fp =>
      intro τ F v_llbc _ _ _ _
      refine .trans ?_ (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.fnDef fp) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | fnDef _ _ => rw [ownValLoanFracCore.eq_def]; iintro %h; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | boxDerefPtr bp it =>
      intro τ F v_llbc _ _ _ _
      refine .trans ?_ (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.boxDerefPtr bp it) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | rawPtr _ _ => rw [ownValLoanFracCore.eq_def]; iintro ⟨%_, %⟨h, _⟩⟩; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | borrowFake tb =>
      intro τ F v_llbc _ _ _ _
      refine .trans ?_ (hzero_tail _ F (fun _ => by rw [valShrFracSum.eq_def]) _)
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.borrowFake tb) τ' v_llbc ⊢@{IProp GF} ⌜v_llbc.hasNoLoans = true⌝ := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | ref _ _ _ => rw [ownValLoanFracCore.eq_def]; iintro ⟨%_, %_, %h, _⟩; subst h; ipureintro; rfl
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | borrowShr ℓ tb =>
      intro τ F v_llbc _ _ _ _
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.borrowShr ℓ tb) τ' v_llbc ⊢@{IProp GF}
          ⌜v_llbc.hasNoLoans = true⌝ ∗
          ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
            (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.borrowShr ℓ tb))) := by
        intro τ'; induction τ' with
        | pattern base _ ih => rw [ownValLoanFracCore.eq_def]; exact ih
        | ref ρ innerTy k =>
          cases k with
          | Mut => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
          | Shared =>
            cases hS : S.get? (L ℓ) with
            | none => rw [ownValLoanFracCore.eq_def]; dsimp only; rw [hS]; iintro %hf; exact False.elim hf
            | some pin =>
              have htok : ownValLoanFracCore env L Γ Γ_symB S γt true F (.borrowShr ℓ tb) (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
                  ∃ (ℓ_w : LLBC.Loan) (q : Qp),
                    ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗ pin.tokOf γt q (L ℓ) := by
                rw [ownValLoanFracCore.eq_def]; dsimp only; rw [hS]; dsimp only
                split
                · iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, _, Htok⟩
                  iexists ℓ_w, q
                  isplitr
                  · ipureintro; exact ⟨hv, hq⟩
                  · iexact Htok
                · iintro ⟨%q, %⟨hv, hq⟩, Htok⟩
                  iexists (L ℓ), q
                  isplitr
                  · ipureintro; exact ⟨hv, hq⟩
                  · iexact Htok
              refine htok.trans ?_
              iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Htok⟩
              subst hv
              isplitr; · ipureintro; rfl
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => if ℓ == ℓ_r then q.val else 0)
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.borrowShr ℓ tb))
                (fun ℓ_r => by rw [valShrFracSum.eq_def]; dsimp only; simp [hq, optQpVal])
              rw [← hcongr]
              iapply (fn_symOptPinToks_extract_single L S γt ℓ pin q hS ℓs hnd); iexact Htok
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | box inner ih =>
      intro τ F v_llbc hl hm hd hwf
      simp only [SymVal.hasLoans] at hl; simp only [SymVal.hasMutOrResBorrows] at hm
      simp only [SymVal.dagHasSymB] at hd; rw [ValWF.box_iff] at hwf
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.box inner) τ' v_llbc ⊢@{IProp GF}
          ⌜v_llbc.hasNoLoans = true⌝ ∗
          ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
            (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.box inner))) := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | box innerTy =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | box _ inner_v =>
            refine (ih innerTy F.atInner inner_v hl hm hd hwf).trans ?_
            iintro ⟨%hn, Htoks⟩
            isplitr; · ipureintro; exact hn
            have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
              (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F.atInner ℓ_r inner)
              (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.box inner))
              (fun ℓ_r => by rw [valShrFracSum.eq_def (v := .box inner)])
            rw [← hcongr]; iexact Htoks
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | tuple fs ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ fs, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ fs, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := (ValWF.tuple_iff _).mp hwf
      have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (F₀ : BorShrFracMap),
          (∀ g ∈ gs, g.hasLoans = false ∧ g.hasMutOrResBorrows = false ∧ g.dagHasSymB = false ∧ ValWF krate false g true) →
          (∀ g ∈ gs, ∀ τ₀ F₁ v₀, g.hasLoans = false → g.hasMutOrResBorrows = false → g.dagHasSymB = false → ValWF krate false g true →
            ownValLoanFracCore env L Γ Γ_symB S γt true F₁ g τ₀ v₀ ⊢@{IProp GF}
              ⌜v₀.hasNoLoans = true⌝ ∗
              ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
                (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₁ ℓ_r g))) →
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k gs τs vs ⊢@{IProp GF}
            ⌜vs.all LLBCVal.hasNoLoans = true⌝ ∗
            ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
              (valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k gs)) := by
        intro k gs; induction gs generalizing k with
        | nil =>
          intro τs vs F₀ _ _; cases τs <;> cases vs <;> rw [ownValLoanFracListCore.eq_def] <;>
            first | (iintro _; isplitr; · ipureintro; rfl
                     · iapply (fn_symOptPinToks_empty L S γt _ ℓs fun _ _ => by rw [valShrFracSumList.eq_def]); itrivial)
                  | (iintro %hf; exact False.elim hf)
        | cons g gs ihg =>
          intro τs vs F₀ hg hi; cases τs with
          | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | cons t ts => cases vs with
            | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
            | cons v vs =>
              rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hh, Htl⟩
              have hg0 := hg g (.head _)
              icases (hi g (.head _) t (F₀.atIdx k) v hg0.1 hg0.2.1 hg0.2.2.1 hg0.2.2.2) $$ Hh with ⟨%h1, Ht1⟩
              icases (ihg (k + 1) ts vs F₀ (fun z hz => hg z (.tail _ hz)) (fun z hz => hi z (.tail _ hz))) $$ Htl with ⟨%h2, Ht2⟩
              isplitr; · ipureintro; simp [h1, h2]
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F₀.atIdx k) ℓ_r g +
                            valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r (k + 1) gs)
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs))
                (fun ℓ_r => (valShrFracSumList.eq_def (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs)).symm)
              rw [← hcongr]
              iapply (fn_symOptPinToks_add L S γt _ _
                (fun ℓ_r => valShrFracSum_nonneg _ _ ℓ_r _ g)
                (fun ℓ_r => fn_valShrFracSumList_nonneg _ _ ℓ_r (k + 1) gs F₀) ℓs)
              iframe Ht1 Ht2
      have hsub : ∀ f ∈ fs, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.tuple fs) τ' v_llbc ⊢@{IProp GF}
          ⌜v_llbc.hasNoLoans = true⌝ ∗
          ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
            (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.tuple fs))) := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | tuple τs =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | tuple vs =>
            dsimp only; split
            · refine (hlist 0 fs τs vs F hsub ih).trans ?_
              iintro ⟨%ha, Htoks⟩; isplitr; · ipureintro; simpa using ha
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r 0 fs)
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.tuple fs))
                (fun ℓ_r => by rw [valShrFracSum.eq_def (v := .tuple fs)])
              rw [← hcongr]; iexact Htoks
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | adt adtId rs ts cs trs =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | tuple vs =>
            dsimp only; cases structFieldSymTys? env.krate adtId rs ts cs trs with
            | none => iintro %hf; exact False.elim hf
            | some fTys =>
              dsimp only; split
              · refine (hlist 0 fs fTys vs F hsub ih).trans ?_
                iintro ⟨%ha, Htoks⟩; isplitr; · ipureintro; simpa using ha
                have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                  (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r 0 fs)
                  (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.tuple fs))
                  (fun ℓ_r => by rw [valShrFracSum.eq_def (v := .tuple fs)])
                rw [← hcongr]; iexact Htoks
              · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | variant tyId vid disc fs ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ fs, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ fs, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := ((ValWF.variant_iff _ _ _ _).mp hwf).2
      have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (F₀ : BorShrFracMap),
          (∀ g ∈ gs, g.hasLoans = false ∧ g.hasMutOrResBorrows = false ∧ g.dagHasSymB = false ∧ ValWF krate false g true) →
          (∀ g ∈ gs, ∀ τ₀ F₁ v₀, g.hasLoans = false → g.hasMutOrResBorrows = false → g.dagHasSymB = false → ValWF krate false g true →
            ownValLoanFracCore env L Γ Γ_symB S γt true F₁ g τ₀ v₀ ⊢@{IProp GF}
              ⌜v₀.hasNoLoans = true⌝ ∗
              ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
                (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₁ ℓ_r g))) →
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k gs τs vs ⊢@{IProp GF}
            ⌜vs.all LLBCVal.hasNoLoans = true⌝ ∗
            ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
              (valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k gs)) := by
        intro k gs; induction gs generalizing k with
        | nil =>
          intro τs vs F₀ _ _; cases τs <;> cases vs <;> rw [ownValLoanFracListCore.eq_def] <;>
            first | (iintro _; isplitr; · ipureintro; rfl
                     · iapply (fn_symOptPinToks_empty L S γt _ ℓs fun _ _ => by rw [valShrFracSumList.eq_def]); itrivial)
                  | (iintro %hf; exact False.elim hf)
        | cons g gs ihg =>
          intro τs vs F₀ hg hi; cases τs with
          | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | cons t ts => cases vs with
            | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
            | cons v vs =>
              rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hh, Htl⟩
              have hg0 := hg g (.head _)
              icases (hi g (.head _) t (F₀.atIdx k) v hg0.1 hg0.2.1 hg0.2.2.1 hg0.2.2.2) $$ Hh with ⟨%h1, Ht1⟩
              icases (ihg (k + 1) ts vs F₀ (fun z hz => hg z (.tail _ hz)) (fun z hz => hi z (.tail _ hz))) $$ Htl with ⟨%h2, Ht2⟩
              isplitr; · ipureintro; simp [h1, h2]
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F₀.atIdx k) ℓ_r g +
                            valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r (k + 1) gs)
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs))
                (fun ℓ_r => (valShrFracSumList.eq_def (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs)).symm)
              rw [← hcongr]
              iapply (fn_symOptPinToks_add L S γt _ _
                (fun ℓ_r => valShrFracSum_nonneg _ _ ℓ_r _ g)
                (fun ℓ_r => fn_valShrFracSumList_nonneg _ _ ℓ_r (k + 1) gs F₀) ℓs)
              iframe Ht1 Ht2
      have hsub : ∀ f ∈ fs, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.variant tyId vid disc fs) τ' v_llbc ⊢@{IProp GF}
          ⌜v_llbc.hasNoLoans = true⌝ ∗
          ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
            (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.variant tyId vid disc fs))) := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | adt tyId' rs ts cs trs =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | variant d' vs =>
            dsimp only; split
            · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => iintro %hf; exact False.elim hf
              | some vTys =>
                dsimp only; split
                · refine (hlist 0 fs vTys vs F hsub ih).trans ?_
                  iintro ⟨%ha, Htoks⟩; isplitr; · ipureintro; simpa using ha
                  have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                    (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r 0 fs)
                    (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.variant tyId vid disc fs))
                    (fun ℓ_r => by rw [valShrFracSum.eq_def (v := .variant tyId vid disc fs)])
                  rw [← hcongr]; iexact Htoks
                · iintro %hf; exact False.elim hf
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | array elemTy es ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ es, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ es, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := (ValWF.array_iff _ _).mp hwf
      have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (F₀ : BorShrFracMap),
          (∀ g ∈ gs, g.hasLoans = false ∧ g.hasMutOrResBorrows = false ∧ g.dagHasSymB = false ∧ ValWF krate false g true) →
          (∀ g ∈ gs, ∀ τ₀ F₁ v₀, g.hasLoans = false → g.hasMutOrResBorrows = false → g.dagHasSymB = false → ValWF krate false g true →
            ownValLoanFracCore env L Γ Γ_symB S γt true F₁ g τ₀ v₀ ⊢@{IProp GF}
              ⌜v₀.hasNoLoans = true⌝ ∗
              ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
                (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₁ ℓ_r g))) →
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k gs τs vs ⊢@{IProp GF}
            ⌜vs.all LLBCVal.hasNoLoans = true⌝ ∗
            ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
              (valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k gs)) := by
        intro k gs; induction gs generalizing k with
        | nil =>
          intro τs vs F₀ _ _; cases τs <;> cases vs <;> rw [ownValLoanFracListCore.eq_def] <;>
            first | (iintro _; isplitr; · ipureintro; rfl
                     · iapply (fn_symOptPinToks_empty L S γt _ ℓs fun _ _ => by rw [valShrFracSumList.eq_def]); itrivial)
                  | (iintro %hf; exact False.elim hf)
        | cons g gs ihg =>
          intro τs vs F₀ hg hi; cases τs with
          | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | cons t ts => cases vs with
            | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
            | cons v vs =>
              rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hh, Htl⟩
              have hg0 := hg g (.head _)
              icases (hi g (.head _) t (F₀.atIdx k) v hg0.1 hg0.2.1 hg0.2.2.1 hg0.2.2.2) $$ Hh with ⟨%h1, Ht1⟩
              icases (ihg (k + 1) ts vs F₀ (fun z hz => hg z (.tail _ hz)) (fun z hz => hi z (.tail _ hz))) $$ Htl with ⟨%h2, Ht2⟩
              isplitr; · ipureintro; simp [h1, h2]
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F₀.atIdx k) ℓ_r g +
                            valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r (k + 1) gs)
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs))
                (fun ℓ_r => (valShrFracSumList.eq_def (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs)).symm)
              rw [← hcongr]
              iapply (fn_symOptPinToks_add L S γt _ _
                (fun ℓ_r => valShrFracSum_nonneg _ _ ℓ_r _ g)
                (fun ℓ_r => fn_valShrFracSumList_nonneg _ _ ℓ_r (k + 1) gs F₀) ℓs)
              iframe Ht1 Ht2
      have hsub : ∀ f ∈ es, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.array elemTy es) τ' v_llbc ⊢@{IProp GF}
          ⌜v_llbc.hasNoLoans = true⌝ ∗
          ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
            (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.array elemTy es))) := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | array elemTy' _ =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | array vs =>
            dsimp only; split
            · refine (hlist 0 es _ vs F hsub ih).trans ?_
              iintro ⟨%ha, Htoks⟩; isplitr; · ipureintro; simpa using ha
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r 0 es)
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.array elemTy es))
                (fun ℓ_r => by rw [valShrFracSum.eq_def (v := .array elemTy es)])
              rw [← hcongr]; iexact Htoks
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
    | slice elemTy es ih =>
      intro τ F v_llbc hl hm hd hwf
      have hl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hl; exact hl ⟨f, hf⟩
      have hm' : ∀ f ∈ es, f.hasMutOrResBorrows = false := fun f hf => by
        simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hm; exact hm ⟨f, hf⟩
      have hd' : ∀ f ∈ es, f.dagHasSymB = false := fun f hf => by
        simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hd; exact hd ⟨f, hf⟩
      have hwf' := (ValWF.slice_iff _ _).mp hwf
      have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (F₀ : BorShrFracMap),
          (∀ g ∈ gs, g.hasLoans = false ∧ g.hasMutOrResBorrows = false ∧ g.dagHasSymB = false ∧ ValWF krate false g true) →
          (∀ g ∈ gs, ∀ τ₀ F₁ v₀, g.hasLoans = false → g.hasMutOrResBorrows = false → g.dagHasSymB = false → ValWF krate false g true →
            ownValLoanFracCore env L Γ Γ_symB S γt true F₁ g τ₀ v₀ ⊢@{IProp GF}
              ⌜v₀.hasNoLoans = true⌝ ∗
              ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
                (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₁ ℓ_r g))) →
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k gs τs vs ⊢@{IProp GF}
            ⌜vs.all LLBCVal.hasNoLoans = true⌝ ∗
            ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
              (valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k gs)) := by
        intro k gs; induction gs generalizing k with
        | nil =>
          intro τs vs F₀ _ _; cases τs <;> cases vs <;> rw [ownValLoanFracListCore.eq_def] <;>
            first | (iintro _; isplitr; · ipureintro; rfl
                     · iapply (fn_symOptPinToks_empty L S γt _ ℓs fun _ _ => by rw [valShrFracSumList.eq_def]); itrivial)
                  | (iintro %hf; exact False.elim hf)
        | cons g gs ihg =>
          intro τs vs F₀ hg hi; cases τs with
          | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | cons t ts => cases vs with
            | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
            | cons v vs =>
              rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hh, Htl⟩
              have hg0 := hg g (.head _)
              icases (hi g (.head _) t (F₀.atIdx k) v hg0.1 hg0.2.1 hg0.2.2.1 hg0.2.2.2) $$ Hh with ⟨%h1, Ht1⟩
              icases (ihg (k + 1) ts vs F₀ (fun z hz => hg z (.tail _ hz)) (fun z hz => hi z (.tail _ hz))) $$ Htl with ⟨%h2, Ht2⟩
              isplitr; · ipureintro; simp [h1, h2]
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id (F₀.atIdx k) ℓ_r g +
                            valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r (k + 1) gs)
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs))
                (fun ℓ_r => (valShrFracSumList.eq_def (fun ℓ' => S.ownsSnapFn (L ℓ')) id F₀ ℓ_r k (g :: gs)).symm)
              rw [← hcongr]
              iapply (fn_symOptPinToks_add L S γt _ _
                (fun ℓ_r => valShrFracSum_nonneg _ _ ℓ_r _ g)
                (fun ℓ_r => fn_valShrFracSumList_nonneg _ _ ℓ_r (k + 1) gs F₀) ℓs)
              iframe Ht1 Ht2
      have hsub : ∀ f ∈ es, f.hasLoans = false ∧ f.hasMutOrResBorrows = false ∧ f.dagHasSymB = false ∧ ValWF krate false f true :=
        fun f hf => ⟨hl' f hf, hm' f hf, hd' f hf, hwf' f hf⟩
      have aux : ∀ τ', ownValLoanFracCore env L Γ Γ_symB S γt true F (.slice elemTy es) τ' v_llbc ⊢@{IProp GF}
          ⌜v_llbc.hasNoLoans = true⌝ ∗
          ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r
            (valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.slice elemTy es))) := by
        intro τ'; induction τ' with
        | pattern base _ ihp => rw [ownValLoanFracCore.eq_def]; exact ihp
        | slice elemTy' =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | slice vs =>
            dsimp only; split
            · refine (hlist 0 es _ vs F hsub ih).trans ?_
              iintro ⟨%ha, Htoks⟩; isplitr; · ipureintro; simpa using ha
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r 0 es)
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.slice elemTy es))
                (fun ℓ_r => by rw [valShrFracSum.eq_def (v := .slice elemTy es)])
              rw [← hcongr]; iexact Htoks
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | array elemTy' _ =>
          rw [ownValLoanFracCore.eq_def]; cases v_llbc with
          | array vs =>
            dsimp only; split
            · refine (hlist 0 es _ vs F hsub ih).trans ?_
              iintro ⟨%ha, Htoks⟩; isplitr; · ipureintro; simpa using ha
              have hcongr := fn_symOptPinToks_congr_fn L S γt ℓs
                (fun ℓ_r => valShrFracSumList (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r 0 es)
                (fun ℓ_r => valShrFracSum (fun ℓ' => S.ownsSnapFn (L ℓ')) id F ℓ_r (.slice elemTy es))
                (fun ℓ_r => by rw [valShrFracSum.eq_def (v := .slice elemTy es)])
              rw [← hcongr]; iexact Htoks
            · iintro %hf; exact False.elim hf
          | _ => iintro %hf; exact False.elim hf
        | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      exact aux τ
  intro v_sym τ F v_llbc hl hm hd hwf
  unfold OwnValLoanFrac
  exact hcore v_sym τ F v_llbc hl hm hd hwf

/-- Every `OwnValLoanFrac` relating a non-return clean symbolic value
    (`hasLoans = false ∧ hasMutOrResBorrows = false ∧ dagHasSymB = false ∧ ValWF krate false v true`)
    yields a loan-free runtime `LLBCVal` (`v_llbc.hasNoLoans = true`) ready for `deinit_ownValPlace`! -/
theorem ownValLoanFrac_hasNoLoans_of_clean
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (v_sym : SymVal) (τ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v_sym.hasLoans = false → v_sym.hasMutOrResBorrows = false →
      v_sym.dagHasSymB = false → ValWF krate false v_sym true →
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
        ⌜v_llbc.hasNoLoans = true⌝ :=
  fun v_sym τ F v_llbc hl hm hd hwf =>
    (ownValLoanFrac_clean_extract_symPinToks env L Γ Γ_symB S γt [] List.nodup_nil
      v_sym τ F v_llbc hl hm hd hwf).trans (by iintro ⟨%h, _⟩; ipureintro; exact h)

private theorem fn_absLedger_deposit_list
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState}
    {F_loc F_loc' : LocalId → BorShrFracMap} {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {complSyms : List SymId} {cancelledSym : LLBC.Loan → Rat}
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_r, 0 ≤ f ℓ_r)
    (hcons : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc' F_anon' F_abs ℓ_r complSyms + f ℓ_r =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_r complSyms) :
    ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)),
      ([∗list] ℓ_r ∈ xs.map (·.ℓ_root),
          fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt ℓ_r (f ℓ_r)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc' F_anon' F_abs shrReqs complSyms cancelledSym),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [] => by
    iintro _ _
    iexists []
    isplitr; · ipureintro; rfl
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs => by
    rw [List.map_cons]
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    icases fn_absLedger_deposit_list f hf_nn hcons xs $$ Htoks_tl Htl with ⟨%xs', %hmr, Hxs'⟩
    by_cases hpos : 0 < f e.ℓ_root
    · let q_add : Qp := ⟨f e.ℓ_root, hpos⟩
      have hpin_eq : fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) L S γt e.ℓ_root (f e.ℓ_root) =
          e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold fnSymOptPinTok
        simp only [hpos, ↓reduceDIte, e.hL, e.hS]
        rfl
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc' F_anon' F_abs shrReqs complSyms cancelledSym :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
          q_tot := e.q_tot, hosted := e.hosted, hL := e.hL, hS := e.hS, hq_tot := e.hq_tot
          hscaledQtot := e.hscaledQtot
          hsum := by
            have hs := e.hsum; have hc := hcons e.ℓ_root
            cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind }
      iexists (e' :: xs')
      isplitr; · ipureintro; exact congrArg (e.ℓ_root :: ·) hmr
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]
        iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q =>
          dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · have hf0 : f e.ℓ_root = 0 := by have := hf_nn e.ℓ_root; grind
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc' F_anon' F_abs shrReqs complSyms cancelledSym :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := e.q_ret, q_tot := e.q_tot, hosted := e.hosted, hL := e.hL, hS := e.hS, hq_tot := e.hq_tot
          hscaledQtot := e.hscaledQtot
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_root; rw [hf0, Rat.add_zero] at hc; rw [hc]; exact hs }
      iexists (e' :: xs')
      isplitr; · ipureintro; exact congrArg (e.ℓ_root :: ·) hmr
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · irevert He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'

private theorem fn_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup m
  have hnd_er := cntExtTreeMap_toList_nodup (m.erase k)
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  have hnd2 : ((k, v) :: (m.erase k).toList).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd_er⟩
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'
    by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (heq | hmem)
    · cases heq; exact hm
    · split at hmem
      · cases hmem
      · exact hmem

private theorem fn_list_map_sum_add {α : Type} (xs : List α) (f g h : α → Rat)
    (hpt : ∀ x ∈ xs, f x + g x = h x) :
    (xs.map f).sum + (xs.map g).sum = (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hpt x (.head _)
    have h2 := ih (fun y hy => hpt y (.tail _ hy))
    grind

private theorem fn_list_map_sum_nonneg {α : Type} (xs : List α) (f : α → Rat)
    (hnn : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (hnn x (.head _)) (ih fun y hy => hnn y (.tail _ hy))

/-- `[P1-3]` Concrete non-return local + anonymous slot teardown: drains ALL `.borrowShr`
    pin tokens from clean non-return locals (`x ≠ 0`) and `Ω_end.anons` into `wit.absLedger`
    (clearing `F_loc' x := empty` for `x ≠ 0` and `F_anon' u := empty` for registered anons)
    while deinitializing every stack slot via `LLBCFrame.take_stack_slot` + `deinit_ownValPlace`. -/
theorem finalSymDag_tearNonRetSlots
    (hFuel : BundleFuelStable T pc.bundle)
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (initRes : InitSymResult)
    {Ω_end Ω_fin : SymState} {contract : FinalSymContract} {env_end : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω_end env_end)
    (hfin : FinalSymDag krate initRes Ω_end sc.opaqueAdts Ω_fin contract)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω_end)
    (hDeinit : InstCtxDeinitOk sc.env.hκ.toInstCtx)
    (hndg : ∀ x ∈ (Ω_end.locals.erase 0).toList.map Prod.fst, x ≠ 1 ∨ sc.dropRoot? = none)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hloc_perm : (pref ++ suff).Perm
      ((Ω_end.locals.erase 0).toList.filterMap fun p =>
        match fr.locals.get ⟨mkName p.1⟩ with | some ptr => some (⟨mkName p.1⟩, ptr) | none => none)) :
    let F_loc' : LocalId → BorShrFracMap := fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty
    let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u
    LLBCFrame sc.env.hκ.toInstCtx γt γf -∗
    ([∗list] p ∈ (Ω_end.locals.erase 0).toList,
      OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω_end -∗
    wit.absLedger.inv ==∗
      LLBCFrame sc.env.hκ.toInstCtx γt γf ∗
      listSep (live_local_slot_res T pc.env fr.func) (pref ++ suff) ∗
      ∃ absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
          F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym,
        ⌜absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root)⌝ ∗
        absLedger'.inv := by
  intro F_loc' F_anon'
  have ⟨hclean_env, hclean_bor⟩ : hasNonRetOuterEnvLoan Ω_end = false ∧ noLeakedNonRetBorrows Ω_end = true := by
    cases hfin with | mk _ hce hcb => exact ⟨hce, hcb⟩
  have ⟨hcl_env_loc, hcl_env_an⟩ := hasNonRetOuterEnvLoan_false_spec hclean_env
  have ⟨hcl_bor_loc, hcl_bor_an⟩ := noLeakedNonRetBorrows_true_spec hclean_bor
  have hget0 : Ω_end.getLocal? 0 = some (.live contract.retVal) := fn_finalSymDag_getLocal0 hfin
  let ℓs : List LLBC.Loan := wit.absLedger.entries.map (·.ℓ_root)
  have hnd_ℓs : ℓs.Nodup := wit.absLedger.nodupRoot
  have hzero_er : ∀ x s, (x, s) ∈ (Ω_end.locals.erase 0).toList → x ≠ 0 ∧ Ω_end.getLocal? x = some s := fun x s hm => by
    have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
    rw [Std.ExtTreeMap.getElem?_erase] at hg
    by_cases hx0 : x = 0
    · subst hx0; simp at hg
    · split at hg
      · cases hg
      · exact ⟨hx0, hg⟩
  let locSlotDiff : (LocalId × LocalSlot) → LLBC.Loan → Rat
    | (_, .dead _), _ => 0
    | (x, .live v), ℓ_r => valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_loc x) ℓ_r v
  let anonSlotDiff : (LLBC.Unnamed × SymVal) → LLBC.Loan → Rat
    | (u, v), ℓ_r =>
      if (wit.anonTy? u).isSome then valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_r v else 0
  have hstep_list : ∀ (xs : List (LocalId × LocalSlot)),
      (∀ p ∈ xs, p.1 ≠ 0 ∧ Ω_end.getLocal? p.1 = some p.2 ∧ (p.1 ≠ 1 ∨ sc.dropRoot? = none)) →
      ⊢@{IProp GF}
      LLBCFrame sc.env.hκ.toInstCtx γt γf -∗
      ([∗list] p ∈ xs,
        OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) ==∗
        LLBCFrame sc.env.hκ.toInstCtx γt γf ∗
        listSep (live_local_slot_res T pc.env fr.func) (xs.filterMap fun p =>
          match fr.locals.get ⟨mkName p.1⟩ with | some ptr => some (⟨mkName p.1⟩, ptr) | none => none) ∗
        ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) wit.L wit.S γt ℓ_r
          ((xs.map fun p => locSlotDiff p ℓ_r).sum)) := by
    intro xs; induction xs with
    | nil =>
      intro _
      iintro Hfr _; imodintro; isplitl [Hfr]; · iexact Hfr
      isplitr
      · simp only [List.filterMap_nil, listSep]; itrivial
      · iapply (fn_symOptPinToks_empty wit.L wit.S γt (fun ℓ_r => ([].map fun p => locSlotDiff p ℓ_r).sum) ℓs fun _ _ => rfl); itrivial
    | cons p ps ih =>
      rcases p with ⟨x, sl⟩; intro hps
      have ⟨hne0, hgetx, hndgx⟩ := hps (x, sl) (.head _)
      iintro Hfr Hlist
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hx, Hps⟩
      have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, hd⟩ => by
        rcases hndgx with hn | hnone; exact hn h1; rw [hnone] at hd; cases hd
      cases htyx : sc.localTy? x with
      | none =>
        have hHx_eq : OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x sl = iprop(⌜False⌝) := by
          simp [OwnLocalSlot, ite_eq_right hneg, htyx]
        irevert Hx; rw [hHx_eq]; iintro %hf; exact False.elim hf
      | some τ_x =>
        cases hptyx : sc.localPty? x with
        | none =>
          have hHx_eq : OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x sl = iprop(⌜False⌝) := by
            simp [OwnLocalSlot, ite_eq_right hneg, htyx, hptyx]
          irevert Hx; rw [hHx_eq]; iintro %hf; exact False.elim hf
        | some pty =>
          cases sl with
          | live v_sym =>
            have hHx_eq := OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.argCount wit.F_loc wit.llbcLoc hndgx htyx hptyx v_sym
            irevert Hx; rw [hHx_eq]
            iintro ⟨%id, %ba, %sz, %al, %rty, %⟨hres, hlay, _, _, _⟩, Hloc, Hown, Hfrac⟩
            have hlp_eq : localPlace (GF := GF) T fr x id ba rty.ty sz al =
                iprop(⌜fr.func.locals.get ⟨mkName x⟩ = some rty.ty ∧
                  fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
                  alloc_info (T := T) (GF := GF) id .Stack ba sz al) := rfl
            irevert Hloc; rw [hlp_eq]; iintro ⟨%⟨hfty, hloc_ptr⟩, #Hi0⟩
            have hwf_v : ValWF krate false v_sym true := hwf.partialWF.localsWF x (.live v_sym) hgetx
            have hcl1 := hcl_env_loc x v_sym hne0 hgetx
            have hcl2 := hcl_bor_loc x v_sym hne0 hgetx
            icases ownValLoanFrac_clean_extract_symPinToks sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ℓs hnd_ℓs
              v_sym τ_x (wit.F_loc x) (wit.llbcLoc x) hcl1.2.1 hcl2.1 hcl1.2.2 hwf_v $$ Hfrac with ⟨%hnoLoans, Htok_hd⟩
            imod LLBCFrame.take_stack_slot sc.env.hκ.toInstCtx γt γf id pty (wit.llbcLoc x) $$ Hown Hfr with
              ⟨Hfr1, %ba1, %sz1, %al1, %rty1, %⟨hres1, hlay1⟩, Htok1, Hval⟩
            irevert Htok1; unfold stackSlotTok; iintro ⟨#Hi1, Hal1⟩
            ihave %heq := alloc_info_agree (T := T) (GF := GF) id .Stack .Stack ba1 ba sz1 sz al1 al $$ Hi1 Hi0
            obtain ⟨_, rfl, rfl, rfl⟩ := heq
            have hrty_eq : rty1 = rty := Except.ok.inj (hres1.symm.trans hres); subst hrty_eq
            ihave Hun := deinit_ownValPlace hFuel sc.env.hκ.toInstCtx hDeinit hres γt
              (stackPlace id ba1) (wit.llbcLoc x) hnoLoans $$ Hval
            ihave Hslot := live_local_slot_res_of_uninit pc.env fr.func ⟨mkName x⟩
              { addr := ba1, provenance := some (id, ()) } id sz1 al1 rty1.ty hfty hlay rfl $$ [Hi1 Hal1 Hun]
            · isplitl [Hi1 Hal1]; · { try unfold stackSlotTok; iframe Hi1 Hal1 }
              · have hst_eq : ({ ptr := ThinPointer.widen { addr := ba1, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
                    stackPlace id ba1 := rfl
                rw [hst_eq]; iexact Hun
            imod ih (fun q hq => hps q (.tail _ hq)) $$ Hfr1 Hps with ⟨Hfr2, Hrest_sep, Htok_tl⟩
            imodintro; isplitl [Hfr2]; · iexact Hfr2
            isplitl [Hslot Hrest_sep]
            · dsimp only [List.filterMap_cons]; rw [hloc_ptr]; dsimp only [listSep]; iframe Hslot Hrest_sep
            · have hcongr := fn_symOptPinToks_congr_fn wit.L wit.S γt ℓs
                (fun ℓ_r => valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) _root_.id (wit.F_loc x) ℓ_r v_sym +
                            (ps.map fun p => locSlotDiff p ℓ_r).sum)
                (fun ℓ_r => ((⟨x, .live v_sym⟩ :: ps).map fun p => locSlotDiff p ℓ_r).sum)
                (fun ℓ_r => by simp only [List.map_cons, List.sum_cons, locSlotDiff])
              rw [← hcongr]
              iapply (fn_symOptPinToks_add wit.L wit.S γt _ _
                (fun ℓ_r => valShrFracSum_nonneg _ _ ℓ_r _ v_sym)
                (fun ℓ_r => fn_list_map_sum_nonneg ps _ fun q _ => by
                  rcases q with ⟨_, _ | w⟩ <;> dsimp only [locSlotDiff]
                  · exact Rat.le_refl
                  · exact valShrFracSum_nonneg _ _ ℓ_r _ w)
                ℓs)
              iframe Htok_hd Htok_tl
          | dead τ_d =>
            cases hskip : Bool.or (x == 0) (decide (x ≤ sc.argCount)) with
            | true =>
              have hHx_eq := OwnLocalSlot_dead_prealloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                wit.F_loc wit.llbcLoc hndgx htyx hptyx hskip τ_d
              irevert Hx; rw [hHx_eq]
              iintro ⟨%_, %id, %ba, %sz, %al, %rty, %⟨hres, hlay, _, _, _⟩, Hloc, Hown⟩
              have hlp_eq : localPlace (GF := GF) T fr x id ba rty.ty sz al =
                  iprop(⌜fr.func.locals.get ⟨mkName x⟩ = some rty.ty ∧
                    fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) }⌝ ∗
                    alloc_info (T := T) (GF := GF) id .Stack ba sz al) := rfl
              irevert Hloc; rw [hlp_eq]; iintro ⟨%⟨hfty, hloc_ptr⟩, #Hi0⟩
              imod LLBCFrame.take_stack_slot sc.env.hκ.toInstCtx γt γf id pty .bot $$ Hown Hfr with
                ⟨Hfr1, %ba1, %sz1, %al1, %rty1, %⟨hres1, hlay1⟩, Htok1, Hval⟩
              irevert Htok1; unfold stackSlotTok; iintro ⟨#Hi1, Hal1⟩
              ihave %heq := alloc_info_agree (T := T) (GF := GF) id .Stack .Stack ba1 ba sz1 sz al1 al $$ Hi1 Hi0
              obtain ⟨_, rfl, rfl, rfl⟩ := heq
              have hrty_eq : rty1 = rty := Except.ok.inj (hres1.symm.trans hres); subst hrty_eq
              ihave Hun := deinit_ownValPlace hFuel sc.env.hκ.toInstCtx hDeinit hres γt
                (stackPlace id ba1) .bot rfl $$ Hval
              ihave Hslot := live_local_slot_res_of_uninit pc.env fr.func ⟨mkName x⟩
                { addr := ba1, provenance := some (id, ()) } id sz1 al1 rty1.ty hfty hlay rfl $$ [Hi1 Hal1 Hun]
              · isplitl [Hi1 Hal1]; · { try unfold stackSlotTok; iframe Hi1 Hal1 }
                · have hst_eq : ({ ptr := ThinPointer.widen { addr := ba1, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
                      stackPlace id ba1 := rfl
                  rw [hst_eq]; iexact Hun
              imod ih (fun q hq => hps q (.tail _ hq)) $$ Hfr1 Hps with ⟨Hfr2, Hrest_sep, Htok_tl⟩
              imodintro; isplitl [Hfr2]; · iexact Hfr2
              isplitl [Hslot Hrest_sep]
              · dsimp only [List.filterMap_cons]; rw [hloc_ptr]; dsimp only [listSep]; iframe Hslot Hrest_sep
              · have hcongr := fn_symOptPinToks_congr_fn wit.L wit.S γt ℓs
                  (fun ℓ_r => (ps.map fun p => locSlotDiff p ℓ_r).sum)
                  (fun ℓ_r => ((⟨x, .dead τ_d⟩ :: ps).map fun p => locSlotDiff p ℓ_r).sum)
                  (fun ℓ_r => by simp only [List.map_cons, List.sum_cons, locSlotDiff, Rat.zero_add])
                rw [← hcongr]; iexact Htok_tl
            | false =>
              have hHx_eq := OwnLocalSlot_dead_unalloc_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
                wit.F_loc wit.llbcLoc hndgx htyx hptyx hskip τ_d
              irevert Hx; rw [hHx_eq]; iintro %⟨_, hnone⟩
              imod ih (fun q hq => hps q (.tail _ hq)) $$ Hfr Hps with ⟨Hfr2, Hrest_sep, Htok_tl⟩
              imodintro; isplitl [Hfr2]; · iexact Hfr2
              isplitl [Hrest_sep]
              · simp only [List.filterMap_cons, hnone]; iexact Hrest_sep
              · have hcongr := fn_symOptPinToks_congr_fn wit.L wit.S γt ℓs
                  (fun ℓ_r => (ps.map fun p => locSlotDiff p ℓ_r).sum)
                  (fun ℓ_r => ((⟨x, .dead τ_d⟩ :: ps).map fun p => locSlotDiff p ℓ_r).sum)
                  (fun ℓ_r => by simp only [List.map_cons, List.sum_cons, locSlotDiff, Rat.zero_add])
                rw [← hcongr]; iexact Htok_tl
  have hanon_list : ∀ (us : List (LLBC.Unnamed × SymVal)),
      (∀ p ∈ us, Ω_end.getAnon? p.1 = some p.2) →
      ([∗list] p ∈ us, OwnAnonSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon p.1 p.2) ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, fnSymOptPinTok (T := T) (GF := GF) (Eff := Eff) (pc := pc) wit.L wit.S γt ℓ_r
          ((us.map fun p => anonSlotDiff p ℓ_r).sum)) := by
    intro us; induction us with
    | nil =>
      intro _; iintro _
      iapply (fn_symOptPinToks_empty wit.L wit.S γt (fun ℓ_r => ([].map fun p => anonSlotDiff p ℓ_r).sum) ℓs fun _ _ => rfl); itrivial
    | cons p us ih =>
      rcases p with ⟨u, v_u⟩; intro hus
      have hu := hus (u, v_u) (.head _)
      iintro Hlist
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hlist with ⟨Hu, Hus⟩
      ihave Htl := ih (fun q hq => hus q (.tail _ hq)) $$ Hus
      cases hτu : wit.anonTy? u with
      | none =>
        have hcongr := fn_symOptPinToks_congr_fn wit.L wit.S γt ℓs
          (fun ℓ_r => (us.map fun p => anonSlotDiff p ℓ_r).sum)
          (fun ℓ_r => ((⟨u, v_u⟩ :: us).map fun p => anonSlotDiff p ℓ_r).sum)
          (fun ℓ_r => by simp only [List.map_cons, List.sum_cons, anonSlotDiff, hτu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Rat.zero_add])
        rw [← hcongr]; iexact Htl
      | some τ_u =>
        have hHu_eq : OwnAnonSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon u v_u =
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) v_u τ_u (wit.llbcAnon u) := by
          simp [OwnAnonSlot, hτu]
        irevert Hu; rw [hHu_eq]; iintro Hu
        have hwf_u : ValWF krate false v_u true := hwf.partialWF.anonsWF u v_u hu
        have hca1 := hcl_env_an u v_u hu
        have hca2 := hcl_bor_an u v_u hu
        icases ownValLoanFrac_clean_extract_symPinToks sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ℓs hnd_ℓs
          v_u τ_u (wit.F_anon u) (wit.llbcAnon u) hca1.2.1 hca2.1 hca1.2.2 hwf_u $$ Hu with ⟨_, Hhd⟩
        have hcongr := fn_symOptPinToks_congr_fn wit.L wit.S γt ℓs
          (fun ℓ_r => valShrFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id (wit.F_anon u) ℓ_r v_u +
                      (us.map fun p => anonSlotDiff p ℓ_r).sum)
          (fun ℓ_r => ((⟨u, v_u⟩ :: us).map fun p => anonSlotDiff p ℓ_r).sum)
          (fun ℓ_r => by simp only [List.map_cons, List.sum_cons, anonSlotDiff, hτu, Option.isSome_some, ↓reduceIte])
        rw [← hcongr]
        iapply (fn_symOptPinToks_add wit.L wit.S γt _ _
          (fun ℓ_r => valShrFracSum_nonneg _ _ ℓ_r _ v_u)
          (fun ℓ_r => fn_list_map_sum_nonneg us _ fun q _ => by
            dsimp only [anonSlotDiff]; split
            · exact valShrFracSum_nonneg _ _ ℓ_r _ q.2
            · exact Rat.le_refl)
          ℓs)
        iframe Hhd Htl
  let totDiff : LLBC.Loan → Rat := fun ℓ_r =>
    ((Ω_end.locals.erase 0).toList.map fun p => locSlotDiff p ℓ_r).sum +
    (Ω_end.anons.toList.map fun p => anonSlotDiff p ℓ_r).sum
  have htot_nn : ∀ ℓ_r, 0 ≤ totDiff ℓ_r := fun ℓ_r =>
    Rat.add_nonneg
      (fn_list_map_sum_nonneg _ _ fun q _ => by
        rcases q with ⟨_, _ | w⟩ <;> dsimp only [locSlotDiff]
        · exact Rat.le_refl
        · exact valShrFracSum_nonneg _ _ ℓ_r _ w)
      (fn_list_map_sum_nonneg _ _ fun q _ => by
        dsimp only [anonSlotDiff]; split
        · exact valShrFracSum_nonneg _ _ ℓ_r _ q.2
        · exact Rat.le_refl)
  have hcons : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω_end wit.Γ_symB
          F_loc' F_anon' wit.F_abs ℓ_r wit.complSyms + totDiff ℓ_r =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω_end wit.Γ_symB
          wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := by
    intro ℓ_r
    let owns := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)
    have hperm_loc := fn_extTreeMap_erase_cons_perm Ω_end.locals hget0
    have hloc_sum :
        (Ω_end.locals.toList.map fun (x, s) =>
          match s with
          | .dead _ => 0
          | .live v => valShrFracSum owns id (F_loc' x) ℓ_r v + valSymBShrFracSum owns wit.Γ_symB id ℓ_r v).sum +
        ((Ω_end.locals.erase 0).toList.map fun p => locSlotDiff p ℓ_r).sum =
        (Ω_end.locals.toList.map fun (x, s) =>
          match s with
          | .dead _ => 0
          | .live v => valShrFracSum owns id (wit.F_loc x) ℓ_r v + valSymBShrFracSum owns wit.Γ_symB id ℓ_r v).sum := by
      rw [os_rat_perm_sum_eq (hperm_loc.map _), os_rat_perm_sum_eq (hperm_loc.map _)]
      simp only [List.map_cons, List.sum_cons, F_loc', beq_self_eq_true, ↓reduceIte]
      have hrest := fn_list_map_sum_add (Ω_end.locals.erase 0).toList
        (fun (x, s) => match s with | .dead _ => 0 | .live v => valShrFracSum owns id (F_loc' x) ℓ_r v + valSymBShrFracSum owns wit.Γ_symB id ℓ_r v)
        (fun p => locSlotDiff p ℓ_r)
        (fun (x, s) => match s with | .dead _ => 0 | .live v => valShrFracSum owns id (wit.F_loc x) ℓ_r v + valSymBShrFracSum owns wit.Γ_symB id ℓ_r v)
        (fun ⟨x, s⟩ hm => by
          have ⟨hne0, hgetx⟩ := hzero_er x s hm
          cases s with
          | dead _ => simp [locSlotDiff]
          | live v =>
            dsimp only
            have hcl1 := hcl_env_loc x v hne0 hgetx
            have hF0 : ∀ p ℓ, (F_loc' x).get? p ℓ = none := fun _ _ => by simp [F_loc', hne0, BorShrFracMap.empty]
            rw [fn_valShrFracSum_empty_eq_zero_of_noLoans owns id ℓ_r v (F_loc' x) hcl1.2.1 hF0,
                fn_valSymBShrFracSum_eq_zero_of_dagHasSymB_false owns wit.Γ_symB id ℓ_r v hcl1.2.2]
            simp [locSlotDiff, owns])
      grind
    have han_sum :
        (Ω_end.anons.toList.map fun (u, v) =>
            valShrFracSum owns id (F_anon' u) ℓ_r v + valSymBShrFracSum owns wit.Γ_symB id ℓ_r v).sum +
        (Ω_end.anons.toList.map fun p => anonSlotDiff p ℓ_r).sum =
        (Ω_end.anons.toList.map fun (u, v) =>
            valShrFracSum owns id (wit.F_anon u) ℓ_r v + valSymBShrFracSum owns wit.Γ_symB id ℓ_r v).sum := by
      refine fn_list_map_sum_add Ω_end.anons.toList _ _ _ fun ⟨u, v⟩ hu_mem => ?_
      have hu := (Ω_end.getAnon?_eq_some_iff_mem_toList u v).mpr hu_mem
      have hca1 := hcl_env_an u v hu
      dsimp only [anonSlotDiff, F_anon']
      cases hτu : wit.anonTy? u with
      | none => simp
      | some _ =>
        simp only [Option.isSome_some, ↓reduceIte]
        rw [fn_valShrFracSum_empty_eq_zero_of_noLoans owns id ℓ_r v BorShrFracMap.empty hca1.2.1 (fun _ _ => rfl),
            fn_valSymBShrFracSum_eq_zero_of_dagHasSymB_false owns wit.Γ_symB id ℓ_r v hca1.2.2]
        grind
    unfold stateShrFracSumSym stateShrFracSumPhys
    dsimp only [totDiff]
    grind
  iintro Hfr Hlocs Han Hled
  imod hstep_list (Ω_end.locals.erase 0).toList
    (fun ⟨x, s⟩ hm => ⟨(hzero_er x s hm).1, (hzero_er x s hm).2, hndg x (List.mem_map_of_mem hm)⟩)
    $$ Hfr Hlocs with ⟨Hfr_fin, Hsep, Hloc_toks⟩
  irevert Han; unfold OwnAnonSlots; iintro Han
  ihave Han_toks := (hanon_list Ω_end.anons.toList fun ⟨u, v⟩ hu =>
    (Ω_end.getAnon?_eq_some_iff_mem_toList u v).mpr hu) $$ Han
  ihave Htot_toks := (fn_symOptPinToks_add wit.L wit.S γt
    (fun ℓ_r => ((Ω_end.locals.erase 0).toList.map fun p => locSlotDiff p ℓ_r).sum)
    (fun ℓ_r => (Ω_end.anons.toList.map fun p => anonSlotDiff p ℓ_r).sum)
    (fun ℓ_r => fn_list_map_sum_nonneg _ _ fun q _ => by
      rcases q with ⟨_, _ | w⟩ <;> dsimp only [locSlotDiff]
      · exact Rat.le_refl
      · exact valShrFracSum_nonneg _ _ ℓ_r _ w)
    (fun ℓ_r => fn_list_map_sum_nonneg _ _ fun q _ => by
      dsimp only [anonSlotDiff]; split
      · exact valShrFracSum_nonneg _ _ ℓ_r _ q.2
      · exact Rat.le_refl)
    ℓs) $$ [Hloc_toks Han_toks]
  · iframe Hloc_toks Han_toks
  irevert Hled; unfold AbsShrLoanLedger.inv; iintro Hled
  icases fn_absLedger_deposit_list totDiff htot_nn hcons wit.absLedger.entries $$ Htot_toks Hled with
    ⟨%xs', %hmr, Hxs'⟩
  let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
      F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym :=
    { entries := xs'
      nodupRoot := hmr ▸ wit.absLedger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r hr
        exact List.mem_map.mp (hmr ▸ List.mem_map_of_mem he) }
  imodintro
  isplitl [Hfr_fin]; · iexact Hfr_fin
  isplitl [Hsep]; · iapply (listSep_perm (live_local_slot_res T pc.env fr.func) hloc_perm.symm).1; iexact Hsep
  iexists absLedger'
  isplitr; · ipureintro; exact hmr
  · iexact Hxs'

/-- Concrete `hret_call` discharge for any sized borrow-free return (`info.sig.output.hasBorrows = false`):
    given `∃ a_hi, ⌜bridge.rel ...⌝ ∗ H_out.ownRel` (from `FinalRetExtract` + `SymEnvCoherence`),
    loads `mv` via `H_out.hi_load_val_hiPlace` and packages `live_place_pts ∗ OwnCallRet ... {} γt a_ret rv`
    with zero extra `∀ wit` assumptions! -/
theorem finalSymDag_retCall_borrowFree
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {info : InferredSigSlots} (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (ret_pty : PolyTyId)
    {v_ret : SymVal} {v_llbc : LLBCVal} {F0 : BorShrFracMap}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc}
    (a_ret : sc.ctx.carrier info.sig.output)
    (H_out : HiTyRel T GF Eff pc) (hres_out : sc.env.resolve? info.sig.output = some H_out)
    (hnb : info.sig.output.hasBorrows = false)
    (hsized : H_out.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hty_H : H_out.semInterp.resolvedTy.ty = callee_ty)
    (hcoh_sem : PolyTyMatchesSem sc.env.hκ.toInstCtx ret_pty H_out.semInterp)
    (hrel : OwnValLoanFrac sc.env L Γ Γ_symB S γt F0 v_ret info.sig.output v_llbc ⊢@{IProp GF}
      ∃ a_hi : H_out.HiTy, ⌜sc.bridge.rel info.sig.output H_out hres_out a_ret a_hi⌝ ∗ H_out.ownRel γt a_hi v_llbc)
    (hprov : ret_local_ptr.provenance = some (ret_id, ())) :
    OwnValPlace sc.env L Γ Γ_symB S γt F0 (stackPlace ret_id ret_local_ptr.addr)
        v_ret info.sig.output ret_pty v_llbc ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur γt a_ret rv := by
  iintro Hown
  unfold OwnValPlace
  icases Hown with ⟨Hfrac, Hval⟩
  icases hrel $$ Hfrac with ⟨%a_hi, %hrel_hi, HownRel⟩
  ihave HsemPlace := (hcoh_sem γt (stackPlace ret_id ret_local_ptr.addr) v_llbc).1 $$ Hval
  ihave HhiPlace : H_out.ownHiPlace γt (stackPlace ret_id ret_local_ptr.addr) a_hi v_llbc $$ [HownRel HsemPlace]
  · unfold HiTyRel.ownHiPlace; iframe HownRel HsemPlace
  icases (H_out.hi_load_val_hiPlace γt (stackPlace ret_id ret_local_ptr.addr) a_hi v_llbc hsized) $$ HhiPlace with
    ⟨%mv, Hpts, _, HhiVal⟩
  have hplace_eq : ({ ptr := ret_local_ptr.widen none, aligned := true } : MrPlace) =
      stackPlace ret_id ret_local_ptr.addr := by
    rcases ret_local_ptr with ⟨addr, prov⟩; simp only [ThinPointer.widen] at hprov ⊢; subst hprov; rfl
  iexists ({} : CallBindCursor T GF Eff pc), mv
  isplitl [Hpts]
  · rw [hplace_eq, ← hty_H]; iexact Hpts
  · unfold OwnCallRet
    have hpop : popCallValBindsVal sc.ctx opaqueSpec γt false info.sig.output a_ret ({} : CallBindCursor T GF Eff pc) =
        (true, {}) := by
      rw [popCallValBindsVal.eq_def]; simp [hnb]
    rw [hpop]
    iexists callee_ty
    isplitr; · ipureintro; refine ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [ownCallValCore.eq_def]
    simp only [hnb, Bool.not_false, Option.isSome_none, Bool.false_and, Bool.and_self, ↓reduceIte]
    unfold OwnBorrowFreeArg
    split
    · rename_i hnone; rw [hres_out] at hnone; cases hnone
    · rename_i H hsome
      have hHeq : H = H_out := Option.some.inj (hsome.symm.trans hres_out); subst hHeq
      iexists a_hi; isplitr; · ipureintro; exact ⟨hty_H.symm, hrel_hi⟩
      iexact HhiVal

/-- Concrete `FinalRetExtract`-guarded return builder (`hret_call` discharge without `∀ wit`!):
    given `FinalRetExtract` (`EvalSymVal`) + `SymEnvCoherence` at `Ω_end`, converts
    `OwnValPlace` at local `0` into `live_place_pts ∗ OwnCallRet` for any sized borrow-free return! -/
theorem finalSymDag_retCall_of_evalSymVal
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {Ω_end : SymState} {contract : FinalSymContract} {env_end : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω_end env_end)
    {valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier contract.info.sig.output)}
    (hret : FinalRetExtract krate sc.opaqueAdts fd sc.ctx sc.sglobSig Ω_end contract valOf)
    (a_ret : sc.ctx.carrier contract.info.sig.output) (hval : valOf env_end = some a_ret)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_end wit.Γ wit.Γ_symB wit.S wit.L env_end wit.vals_symB wit.extShrLoans)
    (adtCoh : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolve? τ₁ = sc.env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H)
      (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
      sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TcbTypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    (hTupResolves : ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs)
    (hStructResolves : ∀ id rs ts cs trs fieldTys H,
      structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
      sc.env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs)
    (hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
      enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
      sc.env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
        (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
        (vars[vidFin]).disc = disc ∧
        enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
        H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields)
    (hnb : contract.info.sig.output.hasBorrows = false)
    (hpl : contract.retVal.isPlain = true) (hnbd : boxDerefPtrPlacesInVal contract.retVal = [])
    (hget0 : Ω_end.getLocal? 0 = some (.live contract.retVal))
    (H_out : HiTyRel T GF Eff pc) (hres_out : sc.env.resolve? contract.info.sig.output = some H_out)
    (hsized : H_out.semInterp.resolvedTy.pointee.layout.isSized = true)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (ret_id : AllocId) (ret_pty : PolyTyId)
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hty_H : H_out.semInterp.resolvedTy.ty = callee_ty)
    (hcoh_sem : PolyTyMatchesSem sc.env.hκ.toInstCtx ret_pty H_out.semInterp)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc 0)
        (stackPlace ret_id ret_local_ptr.addr) contract.retVal contract.info.sig.output ret_pty (wit.llbcLoc 0) ⊢@{IProp GF}
      ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur γt a_ret rv :=
  let heval := (hret.hval env_end a_ret).mp hval
  let hSyms : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ contract.retVal → SymStateContainsEnvSymTy Ω_end σ₀ τ₀ :=
    fun _ _ hsym => Or.inl ⟨0, contract.retVal, hget0, hsym⟩
  finalSymDag_retCall_borrowFree sc γt opaqueSpec ret_local_ptr callee_ty ret_id ret_pty a_ret H_out hres_out
    hnb hsized hty_H hcoh_sem
    (OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge adtCoh sc.sglob sc.sglobSig
      Ω_end wit.Γ wit.Γ_symB wit.S wit.L env_end γt hcoh hEraseRes hEraseCoh hPatternTy hTupResolves
      hStructResolves hEnumResolves heval hpl hnbd hSyms (wit.F_loc 0) (wit.llbcLoc 0) hres_out)
    hprov

/-- Single-witness exit extractor (`CharonStateInterp_extPin_elim` wired to `charonExtPinHook`):
    extracts return `stackSlotTok` + `live_place_pts`, non-return `live_local_slot_res` teardown
    slots, `OwnCallRet`, `InterpAbsDag`, `InterpAbsShrDagEager`, `wit.absLedger.inv`, `wit.statRes.inv`,
    `wit.dynStatRes.inv`, and `wit.extShrRetired` all on the **exact same witness `wit`** with
    `hpin : CharonFnExtPinInv ... wit` (eliminating `wit₁ ≠ wit₂`). -/
theorem finalSymDag_extract_ownCallRet
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (initRes : InitSymResult)
    (L₀ : LLBC.Loan → LLBC.Loan) (S₀ : ShrLoanPin T GF Eff pc)
    (slotRes₀ : SlotResMap sc.ctx GF) (initOutShrPhysLoans : List LLBC.Loan)
    {Ω_end Ω_fin : SymState} {contract : FinalSymContract}
    {env_end : SymExecEnv sc.ctx} {valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier contract.info.sig.output)}
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (P_pin : IProp GF := iprop(emp))
    (hfin : FinalSymDag krate initRes Ω_end sc.opaqueAdts Ω_fin contract)
    (_hret : FinalRetExtract krate sc.opaqueAdts fd sc.ctx sc.sglobSig Ω_end contract valOf)
    (a_ret : sc.ctx.carrier contract.info.sig.output) (_hval : valOf env_end = some a_ret)
    (ret_local_ptr : ThinPointer (BasicProvenance Unit)) (callee_ty : _root_.MiniRust.Ty)
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hndg0 : 0 ≠ 1 ∨ sc.dropRoot? = none)
    (hty0 : sc.localTy? 0 = some contract.info.sig.output) (hpty0 : ∃ pty0, sc.localPty? 0 = some pty0)
    (hloc0 : fr.locals.get ⟨mkName 0⟩ = some ret_local_ptr)
    (htear_other : ∀ wit : CharonStateWit sc γt Ω_end env_end,
      CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
      StateWF krate sc.opaqueAdts sc.ext Ω_end →
      let F_loc' : LocalId → BorShrFracMap := fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty
      let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u
      LLBCFrame sc.env.hκ.toInstCtx γt γf -∗
      ([∗list] p ∈ (Ω_end.locals.erase 0).toList,
        OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
          sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω_end -∗
      wit.absLedger.inv ==∗
        LLBCFrame sc.env.hκ.toInstCtx γt γf ∗
        listSep (live_local_slot_res T pc.env fr.func) (pref ++ suff) ∗
        ∃ absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
            F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym,
          ⌜absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root)⌝ ∗
          absLedger'.inv)
    (hret_call : ∀ (wit : CharonStateWit sc γt Ω_end env_end)
      (ret_id : AllocId) (ret_pty : PolyTyId) (rty : ResolvedTy),
      CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω_end wit.Γ wit.Γ_symB wit.S wit.L env_end wit.vals_symB wit.extShrLoans →
      Ω_end.getLocal? 0 = some (.live contract.retVal) →
      sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
      rty.ty = callee_ty →
      OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc 0)
        (stackPlace ret_id ret_local_ptr.addr) contract.retVal contract.info.sig.output ret_pty (wit.llbcLoc 0) ∗
      LoanPlaceBounds T wit.loanTy? ∗ P_pin ==∗
        ∃ (retCur : CallBindCursor T GF Eff pc) (rv : MrValue),
          live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
          OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur γt a_ret rv ∗ P_pin)
    (hret_ty_eq : ∀ {rty : ResolvedTy} {ret_pty : PolyTyId},
      sc.localPty? 0 = some ret_pty → sc.env.hκ.toInstCtx.resolvePoly? ret_pty false 64 = .ok rty →
      rty.ty = callee_ty) :
    CharonStateInterp sc γt γf fr Ω_end env_end
        (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) ∗
    LLBCFrame sc.env.hκ.toInstCtx γt γf ∗ P_pin ⊢@{IProp GF}
      |={⊤}=> ∃ (wit : CharonStateWit sc γt Ω_end env_end)
        (retCur : CallBindCursor T GF Eff pc) (rv : MrValue)
        (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
          (fun x => if x == 0 then wit.F_loc 0 else BorShrFracMap.empty)
          (fun u => if (wit.anonTy? u).isSome then BorShrFracMap.empty else wit.F_anon u)
          wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit ∧
          ret_local_ptr.provenance = some (ret_id, ()) ∧
          callee_ty.layout? T = some (.Sized ret_sz ret_al) ∧
          StateWF krate sc.opaqueAdts sc.ext Ω_end ∧
          CharonWireCoherent Ω_end env_end.innerOrigin wit.ectx ∧
          ExtRootLoanMapInj sc.ext Ω_end sc.sglob wit.L ∧
          CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
          CallShrWandsBag.fAbsFreeCoherent Ω_end wit.F_abs wit.F_abs_free wit.callShrBag ∧
          absLedger'.entries.map (·.ℓ_root) = wit.absLedger.entries.map (·.ℓ_root)⌝ ∗
        LLBCFrame sc.env.hκ.toInstCtx γt γf ∗
        stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
        live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) rv callee_ty ∗
        listSep (live_local_slot_res T pc.env fr.func) (pref ++ suff) ∗
        OwnCallRet sc.env sc.ctx sc.bridge opaqueSpec retCur γt a_ret rv ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_end env_end ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end ∗
        wit.callShrBag.inv ∗
        absLedger'.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
        ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) ∗ P_pin := by
  iintro ⟨Hst, Hframe, HpinP⟩
  icases (CharonStateInterp_unfold sc γt γf fr Ω_end env_end
    (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans)).1 $$ Hst with ⟨%wit, Hbody⟩
  irevert Hbody; unfold CharonStateInterpBody CharonExtRetInv
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, _, _, _, _, _, _, hsymBF, hfAbsF, hpin⟩,
    _, Hloc, Han, _, _, _, Hdag, Hshr, Hbag, _, HabsLed, Hstat, Hdyn, _, #Hlb, ⟨Hret, _⟩⟩
  have hget0 : Ω_end.getLocal? 0 = some (.live contract.retVal) := fn_finalSymDag_getLocal0 hfin
  obtain ⟨ret_pty, hpty0_eq⟩ := hpty0
  icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
    sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω_end hget0).mp $$ Hloc with ⟨H0, Hrest_loc⟩
  have hH0_eq := OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.argCount
    wit.F_loc wit.llbcLoc hndg0 hty0 hpty0_eq contract.retVal
  irevert H0; rw [hH0_eq]
  iintro ⟨%ret_id, %ba0, %sz0, %al0, %rty0, %⟨hres0, hlay0, _, _, _⟩, HlocPlace0, Hown0, Hfrac0⟩
  have hlp0_eq : localPlace (GF := GF) T fr 0 ret_id ba0 rty0.ty sz0 al0 =
      iprop(⌜fr.func.locals.get ⟨mkName 0⟩ = some rty0.ty ∧
        fr.locals.get ⟨mkName 0⟩ = some { addr := ba0, provenance := some (ret_id, ()) }⌝ ∗
        alloc_info (T := T) (GF := GF) ret_id .Stack ba0 sz0 al0) := rfl
  irevert HlocPlace0; rw [hlp0_eq]; iintro ⟨%⟨_, hloc0'⟩, #Hi0⟩; rw [hloc0] at hloc0'; cases hloc0'
  have hcompat : rty0.ty = callee_ty := hret_ty_eq hpty0_eq hres0
  imod LLBCFrame.take_stack_slot sc.env.hκ.toInstCtx γt γf ret_id ret_pty (wit.llbcLoc 0) $$ Hown0 Hframe with
    ⟨Hframe1, %ba1, %sz1, %al1, %rty1, %⟨hres1, hlay1⟩, Htok1, Hval0⟩
  irevert Htok1; unfold stackSlotTok; iintro ⟨#Hi1, Hal1⟩
  ihave %heq := alloc_info_agree (T := T) (GF := GF) ret_id .Stack .Stack ba1 ba0 sz1 sz0 al1 al0 $$ Hi1 Hi0
  obtain ⟨_, rfl, rfl, rfl⟩ := heq
  have hrty1 : rty1 = rty0 := Except.ok.inj (hres1.symm.trans hres0); subst hrty1
  imod htear_other wit hpin hwf $$ Hframe1 Hrest_loc Han HabsLed with ⟨Hframe2, Hother, %absLedger', %hm_led, HabsLed'⟩
  imod hret_call wit ret_id ret_pty rty1 hpin hcoh hget0 hpty0_eq hres0 hcompat $$ [Hfrac0 Hval0 Hlb HpinP] with
    ⟨%retCur, %rv, Hlive0, HcallRet, HpinP'⟩
  · isplitl [Hfrac0 Hval0]
    · unfold OwnValPlace; iframe Hfrac0 Hval0
    · isplitr [HpinP]
      · iexact Hlb
      · iexact HpinP
  imodintro; iexists wit, retCur, rv, ret_id, sz1, al1, absLedger'
  isplitr; · ipureintro; exact ⟨hpin, rfl, hcompat ▸ hlay1, hwf, hwire, hinj, hsymBF, hfAbsF, hm_led⟩
  iframe Hframe2; isplitl [Hi1 Hal1]; · iframe Hi1 Hal1
  iframe Hlive0 Hother HcallRet Hdag Hshr Hbag HabsLed' Hstat Hdyn Hret HpinP'

/-- Core single-abstraction `OwnAbsDagEntry` execution lemma at `FinalSymDag`:
    threads parent/consumer `ectx.edgeRes` and `edgesExtraIn`/`edgesExtraOut` directly so
    both edge-free (`edges = []`, `edgeRes = emp`) and `[P1-8]` `'b : 'a` outlives-edge DAGs
    (such as `choose<'a, 'b>`) execute cleanly! -/
theorem finalSymDag_slotClosure_core {α : Type _}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    {A : RegionAbs} (TermPost' : TerminationInfo → IProp GF) (m₀ : SlotValMap sc.ctx)
    (cont : SlotValMap sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : α → IProp GF) :
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_end wit.edges A (wit.F_abs A.id) -∗
    NaPool γt (↑unsyncN) -∗
    InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m₀ A.entries -∗
    WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.inWiresOf A.id) m₀ -∗
    ([∗list] pid ∈ A.parents, wit.ectx.edgeRes pid A.id m₀) -∗
    ([∗list] p ∈ edgesExtraIn wit.edges A.id, p.2 m₀) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost' (env_end.backs A.id m₀ >>= cont) Ψ -∗
    |={⊤}=> ∃ m_out : SlotValMap sc.ctx,
      ⌜OutputKeyDom A (wit.ectx.outWiresOf A.id) (wit.ectx.retiredWires A.id) m_out⌝ ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_out A.entries (wit.F_abs A.id) ∗
      WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.outWiresOf A.id) m_out ∗
      ([∗list] cid ∈ wit.ectx.consumers A.id, wit.ectx.edgeRes A.id cid m_out) ∗
      ([∗list] p ∈ edgesExtraOut wit.edges A.id, p.2 m_out) ∗
      Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost' (cont m_out) Ψ := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hheld, %_, Hwand⟩ Hpool Hin Hwin Hpar HexIn Hwp
  irevert Hwp; rw [Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  imod Hwand $$ %m₀ %TermPost' %_ Hheld Hpool Hin Hwin Hpar HexIn Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hwp_rest⟩
  imodintro; iexists m_out; isplitr; · ipureintro; exact hdom
  iframe Hpool' Hout Hwout Hcons HexOut Hwp_rest

/-- Edge-free specialization of `finalSymDag_slotClosure_core` when `edgeRes` on `A` is `emp`
    and `edgesExtraIn wit.edges A.id = []`. -/
theorem finalSymDag_slotClosure_core_noEdges {α : Type _}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    {A : RegionAbs} (m₀ : SlotValMap sc.ctx)
    (hedRes : ∀ pid ∈ A.parents, ⊢@{IProp GF} wit.ectx.edgeRes pid A.id m₀)
    (hexIn_nil : edgesExtraIn wit.edges A.id = [])
    (TermPost' : TerminationInfo → IProp GF) (cont : SlotValMap sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) α)
    (Ψ : α → IProp GF) :
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_end wit.edges A (wit.F_abs A.id) -∗
    NaPool γt (↑unsyncN) -∗
    InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m₀ A.entries -∗
    WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.inWiresOf A.id) m₀ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost' (env_end.backs A.id m₀ >>= cont) Ψ -∗
    |={⊤}=> ∃ m_out : SlotValMap sc.ctx,
      ⌜OutputKeyDom A (wit.ectx.outWiresOf A.id) (wit.ectx.retiredWires A.id) m_out⌝ ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_out A.entries (wit.F_abs A.id) ∗
      WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.outWiresOf A.id) m_out ∗
      Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost' (cont m_out) Ψ := by
  iintro Hentry Hpool Hin Hwin Hwp
  imod finalSymDag_slotClosure_core sc γt TermPost' m₀ cont Ψ $$ Hentry Hpool Hin Hwin [] [] Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, _, _, Hwp_rest⟩
  · iapply (fn_bigSepL_of_mem fun pid hp => hedRes pid hp)
  · rw [hexIn_nil]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  imodintro; iexists m_out; isplitr; · ipureintro; exact hdom
  iframe Hpool' Hout Hwout Hwp_rest

/-- Concrete structural split of `Ω_end.abs` along `initRes.info.outlivesDagOrder` directly from
    `FinalSymDag.habs_eq` + `buildDagAbsList` + `fn_bigSepL_flatMap` (zero `hsplit_abs` placeholder!). -/
theorem finalSymDag_abs_split
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult)
    {Ω_end Ω_fin : SymState} {contract : FinalSymContract} {env_end : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω_end env_end}
    (hfin : FinalSymDag krate initRes Ω_end sc.opaqueAdts Ω_fin contract) :
    ∃ (pipeEntriesFn mainEntriesFn : RegionVar → List AbsProjEntry),
      ([∗list] A ∈ Ω_end.abs,
        OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_end wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      [∗list] ρ ∈ initRes.info.outlivesDagOrder,
        let id_main := (lookupDagAbsId? initRes.mainAbsIds ρ).getD 0
        let mainOutlParents := (outlivesChildrenFor initRes.info.sig ρ).filterMap (lookupDagAbsId? initRes.mainAbsIds)
        if initRes.info.sig.nestedInnerRegions.contains ρ then
          let id_pipe := (lookupDagAbsId? initRes.pipeAbsIds ρ).getD 0
          let pipeParents := ((initRes.info.sig.outerRegionsOfInner ρ).filter (initRes.info.sig.activeRegions.contains ·)).filterMap
            (lookupDagAbsId? initRes.mainAbsIds)
          let A_pipe : RegionAbs :=
            { id := id_pipe, regions := [ρ], parents := pipeParents, entries := pipeEntriesFn ρ, canEnd := false }
          let A_main : RegionAbs :=
            { id := id_main, regions := [ρ], parents := id_pipe :: mainOutlParents, entries := mainEntriesFn ρ, canEnd := false }
          iprop(OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
              wit.slotRes wit.U wit.ectx env_end wit.edges A_pipe (wit.F_abs A_pipe.id) ∗
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
              wit.slotRes wit.U wit.ectx env_end wit.edges A_main (wit.F_abs A_main.id))
        else
          let A_main : RegionAbs :=
            { id := id_main, regions := [ρ], parents := mainOutlParents, entries := mainEntriesFn ρ, canEnd := false }
          OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
            wit.slotRes wit.U wit.ectx env_end wit.edges A_main (wit.F_abs A_main.id) := by
  cases hfin with
  | @mk _ A_out_ret P_out_ret _ pipeLinksFn outlLinksFn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ habs_eq _ _ =>
    refine ⟨finalPipeEntries initRes P_out_ret pipeLinksFn,
      finalMainEntries initRes A_out_ret pipeLinksFn outlLinksFn, ?_⟩
    rw [habs_eq]
    unfold buildDagAbsList
    refine (fn_bigSepL_flatMap initRes.info.outlivesDagOrder _ _).1.trans ?_
    refine fn_bigSepL_mono_mem fun ρ _ => ?_
    dsimp only
    by_cases hni : initRes.info.sig.nestedInnerRegions.contains ρ = true
    · simp only [hni, ↓reduceIte]
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
      exact BI.sep_mono .rfl (BigSepL.bigSepL_singleton (PROP := IProp GF)).1
    · have hnf : initRes.info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact (BigSepL.bigSepL_singleton (PROP := IProp GF)).1

/-- Discharge `MainBackClosureSpec` on `(ρ, id_m)` directly from `OwnAbsDagEntry` for `A_main`,
    threading `ectx.edgeRes` & `edgesExtraIn`/`edgesExtraOut` cleanly through `hin_bridge` (`[P1-8]`). -/
theorem finalSymDag_mainBackClosure_of_ownAbsDag
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc sc.ctx)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    (contract : FinalSymContract) (hinfo : contract.info = initRes.info) (ρ : RegionVar)
    (spec : BackClosureSpec) (A : RegionAbs)
    (hfind : contract.backClosures.find? (fun s => s.region == ρ && !s.isPipe) = some spec)
    (hAid : A.id = spec.absId)
    (hin_bridge : ∀ a_in,
      OwnMainSlotTuple sc.env sc.ctx sc.bridge opaqueSpec γt ρ
        (initRes.info.sig.output.directMutSlotTysAt ρ).length (initRes.info.sig.output.projMutSlotTysAt ρ).length
        (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.output.nestedMutInnerSlotsAt ρ else []).length
        (initRes.info.sig.output.projMutOrigAdtTysAt ρ)
        (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.output.nestedMutOrigInnerTysAt ρ else [])
        (retCur.mutBinds ρ) (retCur.projMutBinds ρ) (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
        (wirePreds.mainInWire ρ) (unpackRightProd sc.ctx (mainInSlotTysAt initRes.info ρ) a_in) ⊢@{IProp GF}
      ∃ m₀ : SlotValMap sc.ctx,
        ⌜writeSlotKeysRightProd sc.ctx (SlotValMap.empty sc.ctx)
            (finalSpecInKeys contract.info ρ false spec.inEntries (some contract.retVal) env_end.innerOrigin)
            (mainInSlotTysAt contract.info ρ) (cast (by rw [hinfo]) a_in) = some m₀⌝ ∗
        InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m₀ A.entries ∗
        WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.inWiresOf A.id) m₀ ∗
        ([∗list] pid ∈ A.parents, wit.ectx.edgeRes pid A.id m₀) ∗
        ([∗list] p ∈ edgesExtraIn wit.edges A.id, p.2 m₀) ∗
        (∀ m_out : SlotValMap sc.ctx,
          ⌜OutputKeyDom A (wit.ectx.outWiresOf A.id) (wit.ectx.retiredWires A.id) m_out⌝ -∗
          InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_out A.entries (wit.F_abs A.id) -∗
          WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.outWiresOf A.id) m_out -∗
          ([∗list] cid ∈ wit.ectx.consumers A.id, wit.ectx.edgeRes A.id cid m_out) -∗
          ([∗list] p ∈ edgesExtraOut wit.edges A.id, p.2 m_out) -∗
          let m_final := m_out.union (routeRetNestedLoans sc.ctx contract.info.sig.nestedInnerRegions
            contract.info.sig.output contract.retVal m₀ env_end.innerOrigin)
          iprop(∃ a_out : rightProdType ((mainOutSlotTysAt initRes.info ρ).map sc.ctx.carrier),
            ⌜readSlotKeysRightProd? sc.ctx m_final
                (finalSpecOutKeys initRes ρ false spec.outEntries (some contract.retVal) env_end.innerOrigin)
                (mainOutSlotTysAt contract.info ρ) = some (cast (by rw [hinfo]) a_out)⌝ ∗
            OwnMainSlotTuple sc.env sc.ctx sc.bridge opaqueSpec γt ρ
              (initRes.info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
              (initRes.info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
              (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
              (initRes.info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ))
              (if initRes.info.sig.nestedInnerRegions.contains ρ then initRes.info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else [])
              (binds.mutBinds ρ) (binds.projMutBinds ρ) (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
              (wirePreds.mainOutWire ρ) (unpackRightProd sc.ctx (mainOutSlotTysAt initRes.info ρ) a_out)
              (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket))) :
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_end wit.edges A (wit.F_abs A.id) ⊢@{IProp GF}
      MainBackClosureSpec sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt ρ
        (cast (by rw [hinfo]) (synthesizeSlotClosure sc.ctx initRes contract env_end ρ false
          (mainInSlotTysAt contract.info ρ) (mainOutSlotTysAt contract.info ρ))) := by
  rcases contract with ⟨c_ret, c_info, c_bc⟩; dsimp only at hinfo hfind hin_bridge ⊢; subst hinfo
  dsimp only [cast_eq] at hin_bridge ⊢
  unfold MainBackClosureSpec
  iintro Hentry %TermPost' %a_in %Ψ_back Hpool Hslots Hwp
  icases hin_bridge a_in $$ Hslots with ⟨%m₀, %hw₀, Hin, Hwin, Hpar, HexIn, Hret_out⟩
  let cont : SlotValMap sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) _ := fun m_out =>
    let m_final := m_out.union (routeRetNestedLoans sc.ctx initRes.info.sig.nestedInnerRegions
      initRes.info.sig.output c_ret m₀ env_end.innerOrigin)
    match readSlotKeysRightProd? sc.ctx m_final
        (finalSpecOutKeys initRes ρ false spec.outEntries (some c_ret) env_end.innerOrigin)
        (mainOutSlotTysAt initRes.info ρ) with
    | none => Aeneas.ITree.ub "final back output slot missing" | some a_out => pure a_out
  have hcl_eq : synthesizeSlotClosure sc.ctx initRes { retVal := c_ret, info := initRes.info, backClosures := c_bc } env_end ρ false
      (mainInSlotTysAt initRes.info ρ) (mainOutSlotTysAt initRes.info ρ) a_in = (env_end.backs A.id m₀ >>= cont) := by
    have hs : List.find? (fun s => s.region == ρ && s.isPipe == false) c_bc = some spec := by simpa using hfind
    dsimp only [synthesizeSlotClosure, cont]; rw [hs]; dsimp only; rw [hw₀, hAid]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1; funext m_out; split <;> simp_all [Aeneas.ITree.ub]
  irevert Hwp; rw [hcl_eq]; iintro Hwp
  imod finalSymDag_slotClosure_core sc γt TermPost' m₀ cont Ψ_back $$ Hentry Hpool Hin Hwin Hpar HexIn Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hwp_rest⟩
  icases Hret_out $$ %m_out [] Hout Hwout Hcons HexOut with ⟨%a_out, %hr_out, Hout_slots⟩; · ipureintro; exact hdom
  have hr2 : cont m_out = Pure.pure a_out := by dsimp only [cont]; rw [hr_out]
  irevert Hwp_rest; rw [hr2, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_ψ
  imod Hwp_ψ with Hψ; imodintro; iexists a_out; iframe Hpool' Hout_slots Hψ

/-- Discharge `PipeBackClosureSpec` on `(ρ, id_p)` directly from `OwnAbsDagEntry` for `A_pipe`,
    threading `ectx.edgeRes` & `edgesExtraIn`/`edgesExtraOut` cleanly through `hin_bridge` (`[P1-8]`). -/
theorem finalSymDag_pipeBackClosure_of_ownAbsDag
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc sc.ctx)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    (contract : FinalSymContract) (hinfo : contract.info = initRes.info) (ρ : RegionVar)
    (spec : BackClosureSpec) (A : RegionAbs)
    (hfind : contract.backClosures.find? (fun s => s.region == ρ && s.isPipe) = some spec)
    (hAid : A.id = spec.absId)
    (hin_bridge : ∀ a_in,
      OwnPipeInNestedSlots sc.env sc.ctx sc.bridge opaqueSpec wirePreds γt ρ
        (collectOuterMutLoansForInnerList sc.ctx opaqueSpec γt ρ false initRes.info.sig.inputs
          (unpackRightProd sc.ctx initRes.info.sig.inputs binds.a_args) binds.toCursor).1
        (binds.nestedProjMutBinds ρ)
        ((unpackRightProd sc.ctx (pipeInSlotTysAt initRes.info ρ) a_in).take
          (initRes.info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length)
        (fun r => binds.shrBinds r ++ retCur.shrBinds r) -∗
      ([∗list] k ↦ p ∈ (unpackRightProd sc.ctx (pipeInSlotTysAt initRes.info ρ) a_in).drop
          (initRes.info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length, wirePreds.pipeInWire ρ k p.1 p.2) -∗
      ∃ m₀ : SlotValMap sc.ctx,
        ⌜writeSlotKeysRightProd sc.ctx (SlotValMap.empty sc.ctx)
            (finalSpecInKeys contract.info ρ true spec.inEntries (some contract.retVal) env_end.innerOrigin)
            (pipeInSlotTysAt contract.info ρ) (cast (by rw [hinfo]) a_in) = some m₀⌝ ∗
        InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m₀ A.entries ∗
        WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.inWiresOf A.id) m₀ ∗
        ([∗list] pid ∈ A.parents, wit.ectx.edgeRes pid A.id m₀) ∗
        ([∗list] p ∈ edgesExtraIn wit.edges A.id, p.2 m₀) ∗
        (∀ m_out : SlotValMap sc.ctx,
          ⌜OutputKeyDom A (wit.ectx.outWiresOf A.id) (wit.ectx.retiredWires A.id) m_out⌝ -∗
          InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_out A.entries (wit.F_abs A.id) -∗
          WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (wit.ectx.outWiresOf A.id) m_out -∗
          ([∗list] cid ∈ wit.ectx.consumers A.id, wit.ectx.edgeRes A.id cid m_out) -∗
          ([∗list] p ∈ edgesExtraOut wit.edges A.id, p.2 m_out) -∗
          ∃ a_out : rightProdType ((pipeOutSlotTysAt initRes.info ρ).map sc.ctx.carrier),
            ⌜readSlotKeysRightProd? sc.ctx m_out
                (finalSpecOutKeys initRes ρ true spec.outEntries (some contract.retVal) env_end.innerOrigin)
                (pipeOutSlotTysAt contract.info ρ) = some (cast (by rw [hinfo]) a_out)⌝ ∗
            OwnPipeOutNestedSlots sc.env sc.ctx sc.bridge opaqueSpec wirePreds γt ρ 0
              (initRes.info.sig.output.nestedMutOrigInnerTysAt ρ) (retCur.nestedProjMutBinds ρ)
              ((unpackRightProd sc.ctx (pipeOutSlotTysAt initRes.info ρ) a_out).take
                (initRes.info.sig.output.nestedMutInnerSlotsAt ρ).length)
              (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
            ([∗list] k ↦ p ∈ (unpackRightProd sc.ctx (pipeOutSlotTysAt initRes.info ρ) a_out).drop
                (initRes.info.sig.output.nestedMutInnerSlotsAt ρ).length, wirePreds.pipeOutWire ρ k p.1 p.2))) :
    OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_end wit.edges A (wit.F_abs A.id) ⊢@{IProp GF}
      PipeBackClosureSpec sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt ρ
        (cast (by rw [hinfo]) (synthesizeSlotClosure sc.ctx initRes contract env_end ρ true
          (pipeInSlotTysAt contract.info ρ) (pipeOutSlotTysAt contract.info ρ))) := by
  rcases contract with ⟨c_ret, c_info, c_bc⟩; dsimp only at hinfo hfind hin_bridge ⊢; subst hinfo
  dsimp only [cast_eq] at hin_bridge ⊢
  unfold PipeBackClosureSpec
  iintro Hentry %TermPost' %a_in %Ψ_pipe Hpool Hnest Hwin_pipe Hwp
  icases hin_bridge a_in $$ Hnest Hwin_pipe with ⟨%m₀, %hw₀, Hin, Hwin, Hpar, HexIn, Hret_out⟩
  let cont : SlotValMap sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) _ := fun m_out =>
    match readSlotKeysRightProd? sc.ctx m_out
        (finalSpecOutKeys initRes ρ true spec.outEntries (some c_ret) env_end.innerOrigin)
        (pipeOutSlotTysAt initRes.info ρ) with
    | none => Aeneas.ITree.ub "final back output slot missing" | some a_out => pure a_out
  have hcl_eq : synthesizeSlotClosure sc.ctx initRes { retVal := c_ret, info := initRes.info, backClosures := c_bc } env_end ρ true
      (pipeInSlotTysAt initRes.info ρ) (pipeOutSlotTysAt initRes.info ρ) a_in = (env_end.backs A.id m₀ >>= cont) := by
    have hs : List.find? (fun s => s.region == ρ && s.isPipe == true) c_bc = some spec := by simpa using hfind
    dsimp only [synthesizeSlotClosure, cont]; rw [hs]; dsimp only; rw [hw₀, hAid]
    simp only [↓reduceIte]
    congr 1; funext m_out; split <;> simp_all [Aeneas.ITree.ub]
  irevert Hwp; rw [hcl_eq]; iintro Hwp
  imod finalSymDag_slotClosure_core sc γt TermPost' m₀ cont Ψ_pipe $$ Hentry Hpool Hin Hwin Hpar HexIn Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hwp_rest⟩
  icases Hret_out $$ %m_out [] Hout Hwout Hcons HexOut with ⟨%a_out, %hr_out, Hout_nest, Hout_pipe⟩; · ipureintro; exact hdom
  have hr2 : cont m_out = Pure.pure a_out := by dsimp only [cont]; rw [hr_out]
  irevert Hwp_rest; rw [hr2, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_ψ
  imod Hwp_ψ with Hψ; imodintro; iexists a_out; iframe Hpool' Hout_nest Hout_pipe Hψ

/-- Concrete `BackTupleSpec` synthesizer along `initRes.info.outlivesDagOrder`:
    uses `finalSymDag_abs_split` (ZERO `hsplit_abs` placeholder!) and dispatches **both**
    `PipeBackClosureSpec ∗ MainBackClosureSpec` (`ρ ∈ nestedInnerRegions`) and
    `MainBackClosureSpec` (`ρ ∉ nestedInnerRegions`). -/
theorem finalSymDag_synthesizeBackTuple
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    {binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info}
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc sc.ctx)
    {Ω_end Ω_fin : SymState} {contract : FinalSymContract} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    (hfin : FinalSymDag krate initRes Ω_end sc.opaqueAdts Ω_fin contract) (hinfo : contract.info = initRes.info)
    (hreg_pipe_main : ∀ (pipeEntriesFn mainEntriesFn : RegionVar → List AbsProjEntry)
      (ρ : RegionVar), ρ ∈ initRes.info.outlivesDagOrder →
      initRes.info.sig.nestedInnerRegions.contains ρ = true →
      let id_pipe := (lookupDagAbsId? initRes.pipeAbsIds ρ).getD 0
      let pipeParents := ((initRes.info.sig.outerRegionsOfInner ρ).filter (initRes.info.sig.activeRegions.contains ·)).filterMap
        (lookupDagAbsId? initRes.mainAbsIds)
      let id_main := (lookupDagAbsId? initRes.mainAbsIds ρ).getD 0
      let mainOutlParents := (outlivesChildrenFor initRes.info.sig ρ).filterMap (lookupDagAbsId? initRes.mainAbsIds)
      let A_pipe : RegionAbs := { id := id_pipe, regions := [ρ], parents := pipeParents, entries := pipeEntriesFn ρ, canEnd := false }
      let A_main : RegionAbs := { id := id_main, regions := [ρ], parents := id_pipe :: mainOutlParents, entries := mainEntriesFn ρ, canEnd := false }
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_end wit.edges A_pipe (wit.F_abs A_pipe.id) ∗
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_end wit.edges A_main (wit.F_abs A_main.id) ⊢@{IProp GF}
      BackTupleSpecAux sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
        [ρ] (cast (by rw [hinfo]) (synthesizeFinalBackTupleAux sc.ctx initRes contract env_end [ρ])))
    (hreg_main_only : ∀ (mainEntriesFn : RegionVar → List AbsProjEntry)
      (ρ : RegionVar), ρ ∈ initRes.info.outlivesDagOrder →
      initRes.info.sig.nestedInnerRegions.contains ρ = false →
      let id_main := (lookupDagAbsId? initRes.mainAbsIds ρ).getD 0
      let mainOutlParents := (outlivesChildrenFor initRes.info.sig ρ).filterMap (lookupDagAbsId? initRes.mainAbsIds)
      let A_main : RegionAbs := { id := id_main, regions := [ρ], parents := mainOutlParents, entries := mainEntriesFn ρ, canEnd := false }
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_end wit.edges A_main (wit.F_abs A_main.id) ⊢@{IProp GF}
      BackTupleSpecAux sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
        [ρ] (cast (by rw [hinfo]) (synthesizeFinalBackTupleAux sc.ctx initRes contract env_end [ρ]))) :
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_end env_end ⊢@{IProp GF}
      BackTupleSpec sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
        (cast (by rw [hinfo]) (synthesizeFinalBackTuple sc.ctx initRes contract env_end)) := by
  rcases contract with ⟨c_ret, c_info, c_bc⟩; dsimp only at hinfo hreg_pipe_main hreg_main_only ⊢; subst hinfo
  dsimp only [cast_eq] at hreg_pipe_main hreg_main_only ⊢
  obtain ⟨pipeEntriesFn, mainEntriesFn, hsplit⟩ := finalSymDag_abs_split sc γt initRes hfin
  let nodePred : RegionVar → IProp GF := fun ρ =>
    let id_main := (lookupDagAbsId? initRes.mainAbsIds ρ).getD 0
    let mainOutlParents := (outlivesChildrenFor initRes.info.sig ρ).filterMap (lookupDagAbsId? initRes.mainAbsIds)
    if initRes.info.sig.nestedInnerRegions.contains ρ then
      let id_pipe := (lookupDagAbsId? initRes.pipeAbsIds ρ).getD 0
      let pipeParents := ((initRes.info.sig.outerRegionsOfInner ρ).filter (initRes.info.sig.activeRegions.contains ·)).filterMap
        (lookupDagAbsId? initRes.mainAbsIds)
      let A_pipe : RegionAbs := { id := id_pipe, regions := [ρ], parents := pipeParents, entries := pipeEntriesFn ρ, canEnd := false }
      let A_main : RegionAbs := { id := id_main, regions := [ρ], parents := id_pipe :: mainOutlParents, entries := mainEntriesFn ρ, canEnd := false }
      iprop(OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_end wit.edges A_pipe (wit.F_abs A_pipe.id) ∗
        OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_end wit.edges A_main (wit.F_abs A_main.id))
    else
      let A_main : RegionAbs := { id := id_main, regions := [ρ], parents := mainOutlParents, entries := mainEntriesFn ρ, canEnd := false }
      OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_end wit.edges A_main (wit.F_abs A_main.id)
  have hreg_each : ∀ ρ ∈ initRes.info.outlivesDagOrder,
      nodePred ρ ⊢@{IProp GF}
      BackTupleSpecAux sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
        [ρ] (synthesizeFinalBackTupleAux sc.ctx initRes { retVal := c_ret, info := initRes.info, backClosures := c_bc } env_end [ρ]) := fun ρ hρ => by
    dsimp only [nodePred]
    by_cases hni : initRes.info.sig.nestedInnerRegions.contains ρ = true
    · simp only [hni, ↓reduceIte]; exact hreg_pipe_main pipeEntriesFn mainEntriesFn ρ hρ hni
    · have hnf : initRes.info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact hreg_main_only mainEntriesFn ρ hρ hnf
  have aux : ∀ (regs : List RegionVar) (_ : ∀ ρ ∈ regs, ρ ∈ initRes.info.outlivesDagOrder),
      ([∗list] ρ ∈ regs, nodePred ρ) ⊢@{IProp GF}
      BackTupleSpecAux sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
        regs (synthesizeFinalBackTupleAux sc.ctx initRes { retVal := c_ret, info := initRes.info, backClosures := c_bc } env_end regs) := by
    intro regs hsub; induction regs with
    | nil => rw [BackTupleSpecAux.eq_def]; iintro _; itrivial
    | cons ρ₁ rest ih => cases rest with
      | nil => refine (BigSepL.bigSepL_singleton (PROP := IProp GF)).1.trans (hreg_each ρ₁ (hsub ρ₁ (.head _)))
      | cons ρ₂ tl =>
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_; iintro ⟨H1, Htl⟩
        have hbt_eq : BackTupleSpecAux sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
              (ρ₁ :: ρ₂ :: tl) (synthesizeFinalBackTupleAux sc.ctx initRes { retVal := c_ret, info := initRes.info, backClosures := c_bc } env_end (ρ₁ :: ρ₂ :: tl)) =
            iprop(BackTupleSpecAux sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
                [ρ₁] (synthesizeFinalBackTupleAux sc.ctx initRes { retVal := c_ret, info := initRes.info, backClosures := c_bc } env_end [ρ₁]) ∗
              BackTupleSpecAux sc.env sc.ctx sc.bridge opaqueSpec sc.MSpecs TermPost binds retCur wirePreds γt
                (ρ₂ :: tl) (synthesizeFinalBackTupleAux sc.ctx initRes { retVal := c_ret, info := initRes.info, backClosures := c_bc } env_end (ρ₂ :: tl))) := by
          rw [BackTupleSpecAux.eq_def, synthesizeFinalBackTupleAux.eq_def]
        rw [hbt_eq]; isplitl [H1]; · iapply (hreg_each ρ₁ (hsub ρ₁ (.head _))); iexact H1
        · iapply (ih (fun r hr => hsub r (.tail _ hr))); iexact Htl
  unfold InterpAbsDag BackTupleSpec synthesizeFinalBackTuple
  iintro ⟨_, Hlist⟩; ihave Hsp := hsplit $$ Hlist; iapply (aux initRes.info.outlivesDagOrder (fun _ h => h)); iexact Hsp

/-- Extract `OwnAbsShrEntry ... [] A (wit.F_abs_free A.id)` from `InterpAbsShrDagEager`
    at `(wit.Γ_symB_free, wit.F_abs_free)` for any initial abstraction `A` using
    `CharonFnExtPinInv.initShrReqsEmpty` (`[P1-B16-FIF-4]`). -/
theorem finalSymDag_extract_mainAbsShrEntry
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
    {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit)
    (huniq : ∀ aid, Ω_end.UniqueAbsAt aid)
    {p : RegionVar × AbsId} (hp : p ∈ initRes.mainAbsIds) :
    ∃ A ∈ Ω_end.abs, A.id = p.2 ∧
      (InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end ⊢@{IProp GF}
        OwnAbsShrEntry sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt [] A (wit.F_abs_free A.id) ∗
        InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
          (fun id => if id == A.id then [] else wit.shrReqs id) wit.F_abs_free (Ω_end.removeAbs A.id)) := by
  obtain ⟨A, hA, hid, _⟩ := hpin.initMainAlive p hp
  have hfind : Ω_end.findAbs? A.id = some A := by
    have haux : ∀ (xs : List RegionAbs), xs.countP (·.id == A.id) ≤ 1 → A ∈ xs → xs.find? (·.id == A.id) = some A := by
      intro xs; induction xs with | nil => intro _ hm; cases hm | cons B Bs ih =>
        intro hu hm; simp only [List.find?_cons]; rcases List.mem_cons.mp hm with rfl | htl
        · simp
        · by_cases hb : (B.id == A.id) = true
          · exfalso; simp only [List.countP_cons, hb, ↓reduceIte] at hu
            have hc : 1 ≤ Bs.countP (·.id == A.id) := List.countP_pos_iff.mpr ⟨A, htl, by simp⟩
            omega
          · simp only [hb]; exact ih (by simp only [List.countP_cons, hb, Bool.false_eq_true, ↓reduceIte] at hu; exact hu) htl
    exact haux Ω_end.abs (huniq A.id) hA
  have hi : A.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
  have hreq0 := hpin.initShrReqsEmpty A.id hi
  refine ⟨A, hA, hid, ?_⟩
  simpa only [hreq0] using
    (InterpAbsShrDagEager.to_InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end).trans
      (InterpAbsShrDag_removeAbs hfind (huniq A.id))

/-- `[P1-B99-FSIFC-1]` Relayed caller shared-borrow recovery from `wit.callShrBag.relays`. -/
theorem finalSymDag_extract_initExtShrTok_from_relay
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω_end env_end)
    (b_in : ShrPlaceBind T GF Eff pc) (ℓ_ext : LLBC.Loan)
    (relays : List (CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt))
    (r : CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt) (q_unpark : Option Qp)
    (hr_mem : r ∈ relays) (hr_phys : r.ℓ_phys = b_in.loan)
    (hS_end : wit.S.get? b_in.loan = some (mkHalfShrPinEntry b_in))
    (hsum1 : optQpVal r.q_ret + optQpVal q_unpark = 1) :
    ((wit.L ℓ_ext) ↦addr b_in.place) ∗ (b_in.loan ↦addr b_in.place) ∗
    (mkHalfShrPinEntry b_in).tokOf γt 1 (wit.L ℓ_ext) ∗
    q_unpark.elim iprop(emp) (fun q => (mkHalfShrPinEntry b_in).tokOf γt q b_in.loan) ∗
    ([∗list] x ∈ relays, x.retTok) ⊢@{IProp GF}
      (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u ∗
      ∃ rem_rel : List (CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt), [∗list] x ∈ rem_rel, x.retTok := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hr_mem
  have hpin_r : r.pin = mkHalfShrPinEntry b_in := Option.some.inj (by have h1 := r.hS; rw [hr_phys, hS_end] at h1; exact h1.symm)
  have hjoin : r.retTok ∗ q_unpark.elim iprop(emp) (fun q => (mkHalfShrPinEntry b_in).tokOf γt q b_in.loan) ⊢@{IProp GF}
      (mkHalfShrPinEntry b_in).tokOf γt 1 b_in.loan := by
    unfold CallRelayLedgerEntry.retTok
    cases hqr : r.q_ret <;> cases q_unpark <;> simp only [hqr, Option.elim, optQpVal, Rat.add_zero, Rat.zero_add] at hsum1 ⊢
    · simp at hsum1
    · rename_i q2; rw [show q2 = 1 from Subtype.ext hsum1]; iintro ⟨_, H2⟩; iexact H2
    · rename_i q1; rw [hr_phys, hpin_r, show q1 = 1 from Subtype.ext hsum1]; iintro ⟨H1, _⟩; iexact H1
    · rename_i q1 q2; rw [hr_phys, hpin_r, ← show q1 + q2 = 1 from Subtype.ext hsum1]
      exact (((mkHalfShrPinEntry b_in).instFractionalTokOf γt b_in.loan).fractional q1 q2).mpr
  iintro ⟨#Hext, #Hout, Htok_ext, Hunp, Hrel⟩
  irevert Hrel; rw [hsp]; iintro Hrel
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hrel with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hr, Hpost⟩
  ihave Hone : (mkHalfShrPinEntry b_in).tokOf γt 1 b_in.loan $$ [Hr Hunp]; · { iapply hjoin; iframe Hr Hunp }
  ihave Hcomb := mkHalfShrPinEntry_combine b_in γt (wit.L ℓ_ext) $$ Hext Hout Htok_ext Hone
  icases Hcomb with ⟨Haddr, Hshr⟩; iframe Haddr Hshr
  iexists (pre ++ post); iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost

/-- `[P1-3]` Concrete single-bind external shared-borrow recovery via `CharonFnExtPinInv`
    (`initOutShrAliveOrRetired`, `e.hsum`, `CharonExtRetEntryProp`, & `mkHalfShrPinEntry_combine`):
    handles surviving `A_init`-hosted `.loanShr` roots AND both direct and relayed retired `.loanShr`
    entries in `wit.extShrRetired` (`0` `CharonOutShrRelayed` hypothesis). -/
theorem finalSymDag_extract_initExtShrTok_one
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
    {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    {F_loc' : LocalId → BorShrFracMap} {F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs' : AbsId → List AbsEntryFrac} {shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {cancelledSym : LLBC.Loan → Rat}
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
      F_loc' F_anon' F_abs' shrReqs' wit.complSyms cancelledSym)
    (relays : List (CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt))
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit)
    (b_in : ShrPlaceBind T GF Eff pc) (ℓ_ext : LLBC.Loan)
    (hmem_out : b_in.loan ∈ initOutShrPhysLoans)
    (hS₀_pin : S₀.get? b_in.loan = some (mkHalfShrPinEntry b_in))
    (hsum_zero : ∀ e ∈ absLedger'.entries, e.ℓ_phys = b_in.loan →
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω_end wit.Γ_symB
        F_loc' F_anon' F_abs' e.ℓ_root wit.complSyms = 0)
    (hcanc_zero : ∀ e ∈ absLedger'.entries, e.ℓ_phys = b_in.loan → cancelledSym e.ℓ_root = 0)
    (hrel_full : ∀ rel ∈ relays, rel.ℓ_phys = b_in.loan → optQpVal rel.q_ret = rel.q_tot.val) :
    ((wit.L ℓ_ext) ↦addr b_in.place) ∗ (b_in.loan ↦addr b_in.place) ∗
    (mkHalfShrPinEntry b_in).tokOf γt 1 (wit.L ℓ_ext) ∗
    absLedger'.inv ∗ ([∗list] x ∈ relays, x.retTok) ∗
    ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp relays r) ⊢@{IProp GF}
      (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u ∗
      (∃ (rem_led : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
            F_loc' F_anon' F_abs' shrReqs' wit.complSyms cancelledSym))
         (rem_rel : List (CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt))
         (rem_ret : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
        ([∗list] x ∈ rem_led, x.retTok) ∗ ([∗list] x ∈ rem_rel, x.retTok) ∗
        ([∗list] r ∈ rem_ret, CharonExtRetEntryProp relays r)) := by
  rcases hpin.initOutShrAliveOrRetired b_in.loan hmem_out with
    ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSp, _⟩ | ⟨r, hr, hrp, hq_r, hSp⟩
  · have hS_end : wit.S.get? b_in.loan = some (mkHalfShrPinEntry b_in) := hSp.trans hS₀_pin
    obtain ⟨e, he_mem, hroot⟩ := absLedger'.covers ℓ_now ⟨A, hA, snap, he⟩
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem he_mem
    have hL_e : e.ℓ_phys = b_in.loan := e.hL.symm.trans (hroot ▸ hLp)
    have hpin_e : e.pin = mkHalfShrPinEntry b_in :=
      Option.some.inj (by have h1 := e.hS; rw [hL_e, hS_end] at h1; exact h1.symm)
    have hq_1 : e.q_tot = 1 := e.hscaledQtot (by rw [hpin_e]; rfl)
    have hqt : e.q_ret = some 1 := by
      have hs := e.hsum
      rw [hsum_zero e he_mem hL_e, hcanc_zero e he_mem hL_e, Rat.add_zero, Rat.add_zero, hq_1] at hs
      cases hqr : e.q_ret with
      | none => simp [hqr, optQpVal] at hs
      | some q => simp only [hqr, optQpVal] at hs; exact congrArg some (Subtype.ext hs)
    have htok_eq : e.retTok = (mkHalfShrPinEntry b_in).tokOf γt 1 b_in.loan := by
      unfold AbsShrLoanLedgerEntry.retTok; rw [hqt, hL_e, hpin_e]
    iintro ⟨#Hext, #Hout, Htok_ext, Hled, Hrel, Hret⟩
    irevert Hled; unfold AbsShrLoanLedger.inv; rw [hsplit]; iintro Hled
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hled with ⟨Hpre, Hcons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨HretTok, Hpost⟩
    rw [htok_eq]
    ihave Hcomb := mkHalfShrPinEntry_combine b_in γt (wit.L ℓ_ext) $$ Hext Hout Htok_ext HretTok
    icases Hcomb with ⟨Haddr, Hshr⟩; iframe Haddr Hshr
    iexists (pre ++ post), relays, wit.extShrRetired
    iframe Hrel Hret; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost
  · have hS_end : wit.S.get? b_in.loan = some (mkHalfShrPinEntry b_in) := hSp.trans hS₀_pin
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hr
    have hpin_r : r.2.2.2 = mkHalfShrPinEntry b_in :=
      Option.some.inj (by have h1 := hpin.extShrRetiredPin r hr; rw [hrp, hS_end] at h1; exact h1.symm)
    have hq1 : r.2.2.1 = 1 := hq_r (by rw [hpin_r]; rfl)
    iintro ⟨#Hext, #Hout, Htok_ext, Hled, Hrel, Hret⟩
    irevert Hret; rw [hsp]; iintro Hret
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hret with ⟨Hpre, Hcons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hr, Hpost⟩
    irevert Hr; unfold CharonExtRetEntryProp; iintro (Hr_tok | %⟨_, rel, hrel_mem, hrel_phys, hrel_q, _⟩)
    · have hr_eq : r.2.2.2.tokOf γt r.2.2.1 r.2.1 = (mkHalfShrPinEntry b_in).tokOf γt 1 b_in.loan := by
        rw [hrp, hpin_r, hq1]
      rw [hr_eq]
      ihave Hcomb := mkHalfShrPinEntry_combine b_in γt (wit.L ℓ_ext) $$ Hext Hout Htok_ext Hr_tok
      icases Hcomb with ⟨Haddr, Hshr⟩; iframe Haddr Hshr
      iexists absLedger'.entries, relays, (pre ++ post)
      isplitl [Hled]; · { unfold AbsShrLoanLedger.inv; iexact Hled }
      iframe Hrel; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost
    · have hsum1 : optQpVal rel.q_ret + optQpVal (none : Option Qp) = 1 := by
        rw [optQpVal, Rat.add_zero, hrel_full rel hrel_mem (hrel_phys.trans hrp), hrel_q, hq1]; rfl
      ihave Hcomb := finalSymDag_extract_initExtShrTok_from_relay sc γt wit b_in ℓ_ext relays rel none
        hrel_mem (hrel_phys.trans hrp) hS_end hsum1 $$ [Hext Hout Htok_ext Hrel]
      · isplitr; · iexact Hext
        isplitr; · iexact Hout
        iframe Htok_ext Hrel; dsimp only [Option.elim]; itrivial
      icases Hcomb with ⟨Haddr, Hshr, %rem_rel, Hrem_rel⟩; iframe Haddr Hshr
      iexists absLedger'.entries, rem_rel, (pre ++ post)
      isplitl [Hled]; · { unfold AbsShrLoanLedger.inv; iexact Hled }
      iframe Hrem_rel; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost

/-- `[P1-3]` Return-borrow-capable twin of `finalSymDag_extract_initExtShrTok_one` for functions
    returning a shared borrow (`fn id_shr<'a>(x: &'a Cell<u32>) -> &'a Cell<u32>`): combines
    the caller-returned `tokOf γt q_ret b_in.loan` with `absLedger'`'s `e.retTok` (`1 - q_ret`)
    to yield full `1` on `b_in.loan`, then closes with `Htok_ext` via `mkHalfShrPinEntry_combine`. -/
theorem finalSymDag_extract_initExtShrTok_one_with_ret
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
    {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    {F_loc' : LocalId → BorShrFracMap} {F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs' : AbsId → List AbsEntryFrac} {shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {cancelledSym : LLBC.Loan → Rat}
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
      F_loc' F_anon' F_abs' shrReqs' wit.complSyms cancelledSym)
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_end env_end wit)
    (b_in : ShrPlaceBind T GF Eff pc) (ℓ_ext : LLBC.Loan) (q_ret : Qp)
    (hmem_out : b_in.loan ∈ initOutShrPhysLoans)
    (hS₀_pin : S₀.get? b_in.loan = some (mkHalfShrPinEntry b_in))
    (hsum_ret : ∀ e ∈ absLedger'.entries, e.ℓ_phys = b_in.loan →
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω_end wit.Γ_symB
        F_loc' F_anon' F_abs' e.ℓ_root wit.complSyms = q_ret.val)
    (hcanc_zero : ∀ e ∈ absLedger'.entries, e.ℓ_phys = b_in.loan → cancelledSym e.ℓ_root = 0)
    (hno_retired : ∀ r ∈ wit.extShrRetired, r.2.1 ≠ b_in.loan) :
    ((wit.L ℓ_ext) ↦addr b_in.place) ∗
    (b_in.loan ↦addr b_in.place) ∗
    (mkHalfShrPinEntry b_in).tokOf γt 1 (wit.L ℓ_ext) ∗
    (mkHalfShrPinEntry b_in).tokOf γt q_ret b_in.loan ∗
    absLedger'.inv ∗
    ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) ⊢@{IProp GF}
      (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u ∗
      (∃ (rem_led : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
            F_loc' F_anon' F_abs' shrReqs' wit.complSyms cancelledSym))
         (rem_ret : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
        ([∗list] x ∈ rem_led, x.retTok) ∗
        ([∗list] r ∈ rem_ret, CharonExtRetEntryProp wit.callShrBag.relays r)) := by
  rcases hpin.initOutShrAliveOrRetired b_in.loan hmem_out with
    ⟨ℓ_now, snap, A, hA, hid, he, hLp, hSp, _⟩ | ⟨r, hr, hrp, _, _⟩
  · have hS_end : wit.S.get? b_in.loan = some (mkHalfShrPinEntry b_in) := hSp.trans hS₀_pin
    obtain ⟨e, he_mem, hroot⟩ := absLedger'.covers ℓ_now ⟨A, hA, snap, he⟩
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem he_mem
    have hL_e : e.ℓ_phys = b_in.loan := e.hL.symm.trans (hroot ▸ hLp)
    have hpin_e : e.pin = mkHalfShrPinEntry b_in :=
      Option.some.inj (by have h1 := e.hS; rw [hL_e, hS_end] at h1; exact h1.symm)
    have hq_1 : e.q_tot = 1 := e.hscaledQtot (by rw [hpin_e]; rfl)
    have hs := e.hsum
    rw [hsum_ret e he_mem hL_e, hcanc_zero e he_mem hL_e, Rat.add_zero, hq_1] at hs
    iintro ⟨#Hext, #Hout, Htok_ext, Htok_ret, Hled, Hret⟩
    irevert Hled; unfold AbsShrLoanLedger.inv; rw [hsplit]; iintro Hled
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hled with ⟨Hpre, Hcons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨HretTok, Hpost⟩
    ihave Hone : (mkHalfShrPinEntry b_in).tokOf γt 1 b_in.loan $$ [Htok_ret HretTok]
    · cases hqr : e.q_ret with
      | none =>
        simp only [hqr, optQpVal, Rat.zero_add] at hs
        rw [show q_ret = 1 from Subtype.ext hs]; iexact Htok_ret
      | some q_led =>
        simp only [hqr, optQpVal] at hs
        have hadd : q_led + q_ret = 1 := Subtype.ext hs
        have heq_tok : e.retTok = (mkHalfShrPinEntry b_in).tokOf γt q_led b_in.loan := by
          unfold AbsShrLoanLedgerEntry.retTok; rw [hqr, hL_e, hpin_e]
        rw [heq_tok, ← hadd]
        iapply (((mkHalfShrPinEntry b_in).instFractionalTokOf γt b_in.loan).fractional q_led q_ret).mpr
        iframe HretTok Htok_ret
    ihave Hcomb := mkHalfShrPinEntry_combine b_in γt (wit.L ℓ_ext) $$ Hext Hout Htok_ext Hone
    icases Hcomb with ⟨Haddr, Hshr⟩; iframe Haddr Hshr
    iexists (pre ++ post), wit.extShrRetired
    iframe Hret; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost
  · exact absurd hrp (hno_retired r hr)

/-- Concrete flat `ShrReturnWands` builder (`binds.compoundShrBinds ρ = []`) over
    `(wit.Γ_symB_free, wit.F_abs_free)`, `wit.callShrBag.inv`, `absLedger'.inv`, and `wit.extShrRetired`
    with effectful unparking `NaPool γt (↑unsyncN) -∗ ... -∗ |={⊤}=> ...` (`[P1-B16-FIF-4]`). -/
theorem finalSymDag_shrReturnWands_flat
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info) (retCur : CallBindCursor T GF Eff pc)
    {Ω_end : SymState} {env_end : SymExecEnv sc.ctx} {wit : CharonStateWit sc γt Ω_end env_end}
    {F_loc' : LocalId → BorShrFracMap} {F_anon' : LLBC.Unnamed → BorShrFracMap}
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_end
      F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
    (hbi : ∀ ρ ∈ initRes.info.sig.activeRegions, binds.compoundShrBinds ρ = [])
    (hflat_wands :
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end ∗
      wit.callShrBag.inv ∗ absLedger'.inv ∗
      ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) ⊢@{IProp GF}
      [∗list] ρ ∈ initRes.info.sig.activeRegions,
        (NaPool γt (↑unsyncN) -∗
          ([∗list] b_ret ∈ retCur.shrBinds ρ,
              (b_ret.loan ↦addr b_ret.place) ∗ b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u) -∗
          |={⊤}=> NaPool γt (↑unsyncN) ∗
            ([∗list] b_in ∈ binds.shrBinds ρ,
              (b_in.loan ↦addr b_in.place) ∗ b_in.H_in.shrHiPlace γt b_in.q b_in.place b_in.a_hi b_in.w b_in.u))) :
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω_end ∗
    wit.callShrBag.inv ∗ absLedger'.inv ∗
    ([∗list] r ∈ wit.extShrRetired, CharonExtRetEntryProp wit.callShrBag.relays r) ⊢@{IProp GF}
      ShrReturnWands opaqueSpec binds retCur γt := by
  refine hflat_wands.trans ?_
  unfold ShrReturnWands
  refine BigSepL.bigSepL_mono fun {_} {ρ} hρ => ?_
  have hmem : ρ ∈ initRes.info.sig.activeRegions := List.mem_of_getElem? hρ
  iintro Hw Hpool ⟨Hshr, _⟩
  imod Hw $$ Hpool Hshr with ⟨Hpool', Hin⟩
  imodintro
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hin]; · iexact Hin
  isplitr
  · rw [hbi ρ hmem]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · unfold OwnOpaqueShrAdtInputs; rw [hbi ρ hmem]; simp only [List.isEmpty_nil, ↓reduceIte]; itrivial

/-- **Milestone `M64` Top-Level Entry-to-Exit Function Soundness Bridge (`fnSound_initAndFinal`)**:
    Allocates `frameMapAuth γf ∅`, runs `InitSymDag` initialization (`M64_init`), executes the body
    CFG via `LCfgWP_adequacy`, extracts `(OwnCallRet, BackTupleSpec, ShrReturnWands)` at
    `FinalSymDag` (`M64_exit`), and closes `LLBC.lfn_wp` via `lcfg_return_live`. -/
theorem fnSound_initAndFinal [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (_sglob : StaticGlobalEnv T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (f_poly : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (opaqueAdts : List TypeDeclId) (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (_cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly opaqueAdts calleeSpecs l1Env)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (mfn : MiniRust.Function) (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty)
    (P_ctx : IProp GF)
    (hbody_cfg : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × _root_.MiniRust.Ty)) (callee_ret_ty : _root_.MiniRust.Ty)
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      P_ctx -∗
      ⌜mfn.locals.get mfn.ret = some callee_ret_ty ∧ callee_fr.func = mfn ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = mfn.start ∧ callee_fr.next_stmt = 0 ∧ callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((mfn.ret, ret_ptr) :: mfn.args.zip arg_ptrs) ∧
        mfn.args.length = args.length ∧ arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt opaqueSpec).Pre γt args -∗
      frameMapAuth (GF := GF) γf (∅ : RtLocMap GhostSlotVal) -∗
      ownFrameCells hvalid.hκ.toInstCtx γt (∅ : RtLocMap GhostSlotVal) -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr mfn.args arg_ptrs args -∗
      |={⊤}=>
        ∃ (exits : BbName → Thread (BasicMem T) → IProp GF),
          LLBCFrame hvalid.hκ.toInstCtx γt γf ∗
          LCfgWP hvalid.hκ.toInstCtx γt γf TermPost tid F exits
            { stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } ∗
          (∀ bb ret_th, ⌜ret_th.curBlock? = some bb⌝ -∗
            LLBCFrame hvalid.hκ.toInstCtx γt γf -∗ NaPool γt F -∗ exits bb ret_th -∗
            live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
            |={⊤}=> ∃ (fr_end : StackFrame (BasicMem T)) (blk : BasicBlock) (ret_local_ptr : ThinPointer (BasicProvenance Unit))
              (ret_val : MrValue) (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit))),
              ⌜ret_th = { stack := callers ++ [caller_fr, fr_end], state := .Enabled, unwind_payloads := up } ∧
                fr_end.func = mfn ∧ fr_end.func.blocks.get fr_end.next_block = some blk ∧
                (fr_end.next_stmt == blk.statements.len) = true ∧ blk.terminator = .Return ∧
                fr_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
                fr_end.locals.get fr_end.func.ret = some ret_local_ptr ∧
                fr_end.locals.entries = pref ++ (fr_end.func.ret, ret_local_ptr) :: suff ∧
                callee_ret_ty.Wf T pc.env.prog⌝ ∗
              LLBCFrame hvalid.hκ.toInstCtx γt γf ∗ NaPool γt F ∗
              (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt opaqueSpec).Post γt ret_val ∗
              (∃ ret_id ret_sz ret_al, ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
                  callee_ret_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
                stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al) ∗
              live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty ∗
              listSep (live_local_slot_res T pc.env fr_end.func) (pref ++ suff) ∗
              live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
              ⌜(aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt opaqueSpec).Post γt ret_val ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ret_ty).run) @>
                  langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                  {{ fun () => (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt opaqueSpec).Post γt ret_val }}⌝)) :
    P_ctx ⊢@{IProp GF}
      lfn_wp pc TermPost mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro HP %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  rcases hp with ⟨rfl, hrloc, hfunc, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsort⟩
  iapply threadWP_fupd
  imod (frameMap_alloc (GF := GF)) with ⟨%γf, Hauth⟩
  ihave Hcells := (ownFrameCells_empty hvalid.hκ.toInstCtx γt).mpr $$ []
  · itrivial
  imod hbody_cfg γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
      callee_ret_ty up $$ HP [] Hpre Hauth Hcells Hret Hargs with ⟨%exits, Hframe, Hcfg, Hexit⟩
  · ipureintro; exact ⟨hrloc, hfunc, hpop, hnb, hns, hex, hperm, hlen1, hlen2, hsort⟩
  imodintro
  iapply (LCfgWP_adequacy hvalid.hκ.toInstCtx γt γf TermPost tid exits _)
  isplitl [Hcfg]; · iexact Hcfg
  isplitl [Hframe]; · iexact Hframe
  isplitl [Hpool]; · iexact Hpool
  iintro %bb %ret_th %hcur Hframe_end Hpool_end Hex_end
  iapply threadWP_fupd
  imod Hexit $$ %bb %ret_th [] Hframe_end Hpool_end Hex_end Hdst with
    ⟨%fr_end, %blk, %ret_local_ptr, %ret_val, %pref, %suff,
      %⟨rfl, hfe, hblk, hstmt, hterm, hpop_e, hloc_e, hent_e, hwf_e⟩,
      Hframe_end, Hpool_end, Hpost, Hret_tok, Hret_live, Hother_live, Hdst_e, %Hderef⟩
  · ipureintro; exact hcur
  imodintro
  iapply (LCfgWP_adequacy (F := F) hvalid.hκ.toInstCtx γt γf TermPost tid (fun _ _ => iprop(False)) _)
  isplitr [Hframe_end Hpool_end]
  · iapply (lcfg_return_live hwide hvalid.hκ.toInstCtx γt γf TermPost tid (fun _ _ => iprop(False))
      caller_fr fr_end callers up blk nb ub caller_ret_ptr ret_local_ptr callee_ret_ty ret_val pref suff
      ((aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt opaqueSpec).Post γt ret_val)
      hblk hstmt hterm hpop_e (hfe.symm ▸ hrloc) hloc_e hent_e hwf_e Hderef)
    iframe Hpost Hret_tok Hret_live Hother_live Hdst_e
    iintro Hpost' Hpool' Hdst_pts
    iapply Hcont $$ [] [Hpost' Hpool'] Hdst_pts
    · ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb
    · dsimp only; iframe Hpost' Hpool'
  · isplitl [Hframe_end]; · iexact Hframe_end
    isplitl [Hpool_end]; · iexact Hpool_end
    iintro %_ %_ _ _ _ Hbot; iexfalso; iexact Hbot

/-- `CrateFnEnv`-indexed specialization of `fnSound_initAndFinal`, binding `opaqueSpec := fnEnv.opaqueSpec`
    and accepting `fnEnv.instValid hvalid` directly as required by `CrateFnSpecsCharon`. -/
theorem fnSound_initAndFinal_of_crateFnEnv [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sglob : StaticGlobalEnv T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (f_poly : PolyFnITreeModel Eff krate fd adtMap aliasFuel)
    (opaqueAdts : List TypeDeclId) (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (cert : BorrowChecksCharonGen krate fd adtMap aliasFuel f_poly opaqueAdts calleeSpecs l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (_hinst : fnEnv.instValid hvalid)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (mfn : MiniRust.Function) (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (P_ctx : IProp GF)
    (hbody_cfg : ∀ (γt : LLBCThreadId) (γf : GName) (F : CoPset)
      (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
      (caller_fr callee_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName)
      (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
      (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
      (args : SpecList (MrValue × _root_.MiniRust.Ty)) (callee_ret_ty : _root_.MiniRust.Ty)
      (up : SpecList (ThinPointer (BasicProvenance Unit))),
      P_ctx -∗
      ⌜mfn.locals.get mfn.ret = some callee_ret_ty ∧ callee_fr.func = mfn ∧
        callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
        callee_fr.next_block = mfn.start ∧ callee_fr.next_stmt = 0 ∧ callee_fr.extra = () ∧
        List.Perm callee_fr.locals.entries ((mfn.ret, ret_ptr) :: mfn.args.zip arg_ptrs) ∧
        mfn.args.length = args.length ∧ arg_ptrs.length = args.length ∧
        LLBC.IrisExt.specMapSorted callee_fr.locals⌝ -∗
      (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt fnEnv.opaqueSpec).Pre γt args -∗
      frameMapAuth (GF := GF) γf (∅ : RtLocMap GhostSlotVal) -∗
      ownFrameCells hvalid.hκ.toInstCtx γt (∅ : RtLocMap GhostSlotVal) -∗
      live_frame_ret_pts T pc.env callee_fr ret_ptr callee_ret_ty -∗
      live_frame_args_pts T pc.env callee_fr mfn.args arg_ptrs args -∗
      |={⊤}=>
        ∃ (exits : BbName → Thread (BasicMem T) → IProp GF),
          LLBCFrame hvalid.hκ.toInstCtx γt γf ∗
          LCfgWP hvalid.hκ.toInstCtx γt γf TermPost tid F exits
            { stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } ∗
          (∀ bb ret_th, ⌜ret_th.curBlock? = some bb⌝ -∗
            LLBCFrame hvalid.hκ.toInstCtx γt γf -∗ NaPool γt F -∗ exits bb ret_th -∗
            live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty -∗
            |={⊤}=> ∃ (fr_end : StackFrame (BasicMem T)) (blk : BasicBlock) (ret_local_ptr : ThinPointer (BasicProvenance Unit))
              (ret_val : MrValue) (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit))),
              ⌜ret_th = { stack := callers ++ [caller_fr, fr_end], state := .Enabled, unwind_payloads := up } ∧
                fr_end.func = mfn ∧ fr_end.func.blocks.get fr_end.next_block = some blk ∧
                (fr_end.next_stmt == blk.statements.len) = true ∧ blk.terminator = .Return ∧
                fr_end.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr ∧
                fr_end.locals.get fr_end.func.ret = some ret_local_ptr ∧
                fr_end.locals.entries = pref ++ (fr_end.func.ret, ret_local_ptr) :: suff ∧
                callee_ret_ty.Wf T pc.env.prog⌝ ∗
              LLBCFrame hvalid.hκ.toInstCtx γt γf ∗ NaPool γt F ∗
              (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt fnEnv.opaqueSpec).Post γt ret_val ∗
              (∃ ret_id ret_sz ret_al, ⌜ret_local_ptr.provenance = some (ret_id, ()) ∧
                  callee_ret_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
                stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al) ∗
              live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ret_ty ∗
              listSep (live_local_slot_res T pc.env fr_end.func) (pref ++ suff) ∗
              live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ret_ty ∗
              ⌜(aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt fnEnv.opaqueSpec).Post γt ret_val ⊢
                WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ret_ty).run) @>
                  langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                  {{ fun () => (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt fnEnv.opaqueSpec).Post γt ret_val }}⌝)) :
    P_ctx ⊢@{IProp GF}
      lfn_wp pc TermPost mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf f_poly binds hadt fnEnv.opaqueSpec) :=
  fnSound_initAndFinal hwide sglob TermPost MSpecs f_poly opaqueAdts calleeSpecs cert
    hvalid hadt info hinf mfn binds fnEnv.opaqueSpec P_ctx hbody_cfg

end FinalSymDagExit

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (initRes : InitSymResult)
    (L₀ : LLBC.Loan → LLBC.Loan) (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (hpin : CharonFnExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω env_exec wit)
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) {A : RegionAbs} (hA : A ∈ Ω.abs) (hcan : A.canEnd = true) :
    A.id ∉ initResAbsIds initRes :=
  hpin.not_mem_initRes_of_canEnd hnd hA hcan

private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (F_mask : CoPset) (callee_ret_ty : _root_.MiniRust.Ty)
    (initRes : InitSymResult)
    (binds : AeneasCallBinds T GF Eff pc sc.ctx initRes.info)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hinit : InitSymDag krate fd sc.ctx.aliasFuel initRes.info initRes.mainAbsIds initRes.pipeAbsIds
      initRes.extEntries initRes.extEntriesPipe initRes.paramVals initRes.state)
    (hext_sc : sc.ext = ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe)
    (hEnv : HiEnvEraseCoherent sc.env sc.ctx sc.bridge)
    (hdecomp : InitArgDecompSpec sc γt γf fr F_mask callee_ret_ty initRes binds args opaqueSpec) :
    sc.sglob.inv ∗ OwnCallArgs sc.env sc.ctx sc.bridge opaqueSpec binds γt args ∗
    frameMapAuth (GF := GF) γf (∅ : RtLocMap GhostSlotVal) ∗
    ownFrameCells sc.env.hκ.toInstCtx γt (∅ : RtLocMap GhostSlotVal) ∗
    live_frame_ret_pts T pc.env fr (fr.locals.get fr.func.ret |>.getD default) callee_ret_ty ∗
    live_frame_args_pts T pc.env fr fr.func.args (fr.func.args.filterMap fr.locals.get) args ⊢@{IProp GF}
      |==> ∃ (Ω_rt : RtLocMap GhostSlotVal) (pack : InitSymPack sc γt initRes binds),
        frameMapAuth (GF := GF) γf Ω_rt ∗
        ownFrameCells sc.env.hκ.toInstCtx γt Ω_rt ∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ F_mask
          (iprop(CharonStateInterp sc γt γf fr initRes.state pack.env₀
              (charonExtPinHook sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀
                pack.initOutShrPhysLoans) ∗
            ⌜CharonFnExtPinInv sc γt initRes pack.L₀ pack.S₀ pack.slotRes₀
              pack.initOutShrPhysLoans initRes.state pack.env₀ pack.wit₀⌝ ∗
            (fun _ _ _ _ => iprop(emp)) pack.L₀ pack.S₀ pack.slotRes₀ pack.initOutShrPhysLoans)) :=
  initSymDag_stateInterp_init sc γt γf fr F_mask callee_ret_ty initRes binds args opaqueSpec (fun _ _ _ _ => iprop(emp)) hinit hext_sc hEnv hdecomp

private noncomputable example : @initSymDag_statRes_build = @initSymDag_statRes_build := rfl
private noncomputable example : @initSymDag_dynStatRes_build = @initSymDag_dynStatRes_build := rfl
private noncomputable example : @init_alloc_dynStatic_pin = @init_alloc_dynStatic_pin := rfl
private noncomputable example : @initSymDag_interp_assemble = @initSymDag_interp_assemble := rfl
private noncomputable example : @ownValLoanFrac_hasNoLoans_of_clean = @ownValLoanFrac_hasNoLoans_of_clean := rfl
private noncomputable example : @finalSymDag_tearNonRetSlots = @finalSymDag_tearNonRetSlots := rfl
private noncomputable example : @finalSymDag_retCall_borrowFree = @finalSymDag_retCall_borrowFree := rfl
private noncomputable example : @finalSymDag_retCall_of_evalSymVal = @finalSymDag_retCall_of_evalSymVal := rfl
private noncomputable example : @finalSymDag_unpack_stateInterp = @finalSymDag_unpack_stateInterp := rfl
private noncomputable example : @finalSymDag_extract_ownCallRet = @finalSymDag_extract_ownCallRet := rfl
private noncomputable example : @finalSymDag_abs_split = @finalSymDag_abs_split := rfl
private noncomputable example : @finalSymDag_mainBackClosure_of_ownAbsDag = @finalSymDag_mainBackClosure_of_ownAbsDag := rfl
private noncomputable example : @finalSymDag_pipeBackClosure_of_ownAbsDag = @finalSymDag_pipeBackClosure_of_ownAbsDag := rfl
private noncomputable example : @finalSymDag_synthesizeBackTuple = @finalSymDag_synthesizeBackTuple := rfl
private noncomputable example : @finalSymDag_extract_mainAbsShrEntry = @finalSymDag_extract_mainAbsShrEntry := rfl
private noncomputable example : @finalSymDag_extract_initExtShrTok_one = @finalSymDag_extract_initExtShrTok_one := rfl
private noncomputable example : @finalSymDag_extract_initExtShrTok_from_relay = @finalSymDag_extract_initExtShrTok_from_relay := rfl
private noncomputable example : @finalSymDag_shrReturnWands_flat = @finalSymDag_shrReturnWands_flat := rfl
private noncomputable example : @fnSound_initAndFinal = @fnSound_initAndFinal := rfl
private noncomputable example : @fnSound_initAndFinal_of_crateFnEnv = @fnSound_initAndFinal_of_crateFnEnv := rfl

end SanityCanaries

end Aeneas.IrisWP
