/-
  Phase-2 Core Frame, `BoxDerefPtrCoherence`, & `StorageLive`/`StorageDead` Re-Assembly Helpers
  (`Aeneas.IrisWP.CharonStateOpsStmtCore`, Wave-3C `M59`).

  Target module path: `Proofs.Aeneas.IrisWP.CharonStateOpsStmtCore`
  Companion module imported by `CharonStateOpsStmtInst` (`CharonStateOpsStmtInst_p2_stage.lean`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceStep
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSoundCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg hiding TypePattern FnPtr
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Frame, `BoxDerefPtrCoherence`, & 20-Conjunct Phase-2 `StorageLive`/`StorageDead` Re-Assembly -/

section StorageAndFrameHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

theorem cssi_mkName_ne_of_lt
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {y loc : LocalId} {pty_loc : PolyTyId}
    (hy_lt : y < UInt32.size / 2) (hml : (loc, pty_loc) ∈ ctx.pf.locals)
    (hne : y ≠ loc) :
    (⟨mkName y⟩ : LocalName) ≠ ⟨mkName loc⟩ := fun heq =>
  have h1 : (y : Nat) < UInt32.size := Nat.lt_trans (show (y : Nat) < UInt32.size / 2 from hy_lt) (by decide)
  have h2 : (loc : Nat) < UInt32.size :=
    Nat.lt_trans (show (loc : Nat) < UInt32.size / 2 from hwf.pfLocals_bound loc pty_loc hml) (by decide)
  hne (mkName_inj h1 h2 (LocalName.mk.inj heq))

theorem cssi_mkName_ne_of_pfLocals
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {y loc : LocalId} {pty_y pty_loc : PolyTyId}
    (hmy : (y, pty_y) ∈ ctx.pf.locals) (hml : (loc, pty_loc) ∈ ctx.pf.locals)
    (hne : y ≠ loc) :
    (⟨mkName y⟩ : LocalName) ≠ ⟨mkName loc⟩ := fun heq =>
  have h1 : (y : Nat) < UInt32.size :=
    Nat.lt_trans (show (y : Nat) < UInt32.size / 2 from hwf.pfLocals_bound y pty_y hmy) (by decide)
  have h2 : (loc : Nat) < UInt32.size :=
    Nat.lt_trans (show (loc : Nat) < UInt32.size / 2 from hwf.pfLocals_bound loc pty_loc hml) (by decide)
  hne (mkName_inj h1 h2 (LocalName.mk.inj heq))

/-- Transport `localPlace T fr y ...` to `fr'` when `fr'.func = ctx.mfn` and
    `fr'.locals.get ⟨mkName y⟩ = fr.locals.get ⟨mkName y⟩`. -/
theorem cssi_localPlace_to_mfn
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {fr fr' : StackFrame (BasicMem T)} {y : LocalId} {τ_y : SymTy} {pty_y : PolyTyId}
    {id : AllocId} {ba : Address} {rty_y : ResolvedTy} {sz : Size} {al : Align}
    (hty : sc.localTy? y = some τ_y) (hpty : sc.localPty? y = some pty_y)
    (hres : sc.env.hκ.toInstCtx.resolvePoly? pty_y false 64 = .ok rty_y)
    (hfn' : fr'.func = ctx.mfn)
    (hloc' : fr'.locals.get ⟨mkName y⟩ = fr.locals.get ⟨mkName y⟩) :
    localPlace T fr y id ba rty_y.ty sz al ⊢@{IProp GF}
      localPlace T fr' y id ba rty_y.ty sz al := by
  have info := hwf.localInfo y τ_y hty
  have hpty_info : sc.localPty? y = some info.pty := hwf.pfLocals_localPty y info.pty info.hmemPf
  have rfl_pty : info.pty = pty_y := Option.some.inj (hpty_info.symm.trans hpty)
  have hrty_eq : info.rty = rty_y := by
    have hres' := hres
    rw [hwf.hκ, ← rfl_pty, info.hres] at hres'
    exact Except.ok.inj hres'
  unfold localPlace
  iintro ⟨%⟨_, hfl⟩, #Halloc⟩
  isplitr
  · ipureintro
    refine ⟨?_, hloc'.trans hfl⟩
    rw [hfn', ← hrty_eq]
    exact info.hmfn
  · iexact Halloc

/-- Extract pure typing & `PolyTyId` domain facts for every slot present in `Ω.locals` from `OwnLocalSlots`
    (works both in ordinary functions and in `drop_glue` via `hdropArg`). -/
theorem cssi_ownLocalSlots_domain
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal) (Ω : SymState) :
    OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω ⊢@{IProp GF}
      ⌜∀ y slot, Ω.getLocal? y = some slot →
        ∃ τ_y pty_y, sc.localTy? y = some τ_y ∧ sc.localPty? y = some pty_y ∧ (y, pty_y) ∈ ctx.pf.locals⌝ ∗
      OwnLocalSlots sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc Ω := by
  have hslot : ∀ (y : LocalId) (slot : LocalSlot),
      OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc y slot ⊢@{IProp GF}
        ⌜∃ τ_y pty_y, sc.localTy? y = some τ_y ∧ sc.localPty? y = some pty_y ∧ (y, pty_y) ∈ ctx.pf.locals⌝ ∗
        OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr
          sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc y slot := by
    intro y slot
    by_cases hdg : y = 1 ∧ sc.dropRoot?.isSome = true
    · rcases hdg with ⟨rfl, hds⟩
      obtain ⟨cfg, hcfg⟩ := Option.isSome_iff_exists.mp hds
      obtain ⟨_, ⟨τ₁, hty₁⟩, _⟩ := hdropArg cfg hcfg
      have info := hwf.localInfo 1 τ₁ hty₁
      have hpty₁ : sc.localPty? 1 = some info.pty := hwf.pfLocals_localPty 1 info.pty info.hmemPf
      iintro H
      isplitr; · ipureintro; exact ⟨τ₁, info.pty, hty₁, hpty₁, info.hmemPf⟩
      iexact H
    · unfold OwnLocalSlot
      simp only [ite_eq_right hdg]
      cases hty : sc.localTy? y with
      | none => iintro %hf; exact False.elim hf
      | some τ_y =>
        cases hpty : sc.localPty? y with
        | none => iintro %hf; exact False.elim hf
        | some pty_y =>
          have info := hwf.localInfo y τ_y hty
          have rfl_p : info.pty = pty_y :=
            Option.some.inj ((hwf.pfLocals_localPty y info.pty info.hmemPf).symm.trans hpty)
          iintro H
          isplitr; · ipureintro; exact ⟨τ_y, pty_y, rfl, rfl, rfl_p ▸ info.hmemPf⟩
          iexact H
  unfold OwnLocalSlots
  have hlist : ∀ (ps : List (LocalId × LocalSlot)),
      ([∗list] p ∈ ps, OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) ⊢@{IProp GF}
      ⌜∀ y s, (y, s) ∈ ps →
        ∃ τ_y pty_y, sc.localTy? y = some τ_y ∧ sc.localPty? y = some pty_y ∧ (y, pty_y) ∈ ctx.pf.locals⌝ ∗
      ([∗list] p ∈ ps, OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) := by
    intro ps; induction ps with
    | nil =>
      iintro H
      isplitr; · ipureintro; intro _ _ hm; cases hm
      iexact H
    | cons hd tl ih =>
      iintro Hcons
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hhd, Htl⟩
      icases hslot hd.1 hd.2 $$ Hhd with ⟨%hhd, Hhd⟩
      icases ih $$ Htl with ⟨%htl, Htl⟩
      isplitr
      · ipureintro; intro y s hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hhd
        · exact htl y s hrest
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      iframe Hhd Htl
  iintro Hlocs
  icases hlist Ω.locals.toList $$ Hlocs with ⟨%hall, Hlocs⟩
  isplitr
  · ipureintro; intro y slot hy
    exact hall y slot ((Ω.getLocal?_eq_some_iff_mem_toList y slot).mp hy)
  iexact Hlocs

/-- Frame a single `OwnLocalSlot` at `y ≠ loc` from `fr` to `fr'` when `fr'.func = ctx.mfn` and
    `∀ z, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z`
    (works both in ordinary functions and in `drop_glue` via `hdropArg`). -/
theorem cssi_ownLocalSlot_frame_mfn
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (hdropArg : ∀ cfg, sc.dropRoot? = some cfg →
      1 ≤ ctx.sb.argCount ∧ (∃ τ₁, sc.localTy? 1 = some τ₁) ∧
      ctx.mfn.locals.get ⟨mkName 1⟩ = some cfg.rawPtrRty.ty)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) {fr fr' : StackFrame (BasicMem T)}
    (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
    {loc y : LocalId} {pty_loc : PolyTyId} (slot : LocalSlot)
    (hmem_loc : (loc, pty_loc) ∈ ctx.pf.locals)
    (hne : y ≠ loc)
    (hfn' : fr'.func = ctx.mfn)
    (hpres : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z) :
    OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc y slot ⊢@{IProp GF}
      OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr'
        sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc y slot := by
  by_cases hdg : y = 1 ∧ sc.dropRoot?.isSome = true
  · rcases hdg with ⟨rfl, hds⟩
    obtain ⟨cfg, hcfg⟩ := Option.isSome_iff_exists.mp hds
    obtain ⟨_, _, hmfn1⟩ := hdropArg cfg hcfg
    have hne_nm : (⟨mkName 1⟩ : LocalName) ≠ ⟨mkName loc⟩ :=
      cssi_mkName_ne_of_lt hwf (by decide) hmem_loc hne
    unfold OwnLocalSlot
    simp only [hcfg, Option.isSome_some, and_self, ↓reduceIte]
    unfold DropGlueRootSlot localPlace
    iintro ⟨%hll1, ⟨%id₁, %ba₁, %sz₁, %al₁, %rty₁, %⟨hres₁, hlay₁, hraw₁, hpos₁, hal₁, hinb₁⟩, ⟨%⟨_, hloc₁⟩, #Halloc₁⟩, Hown₁⟩, #Haddr₁, Hrest⟩
    have hrty₁_eq : rty₁ = cfg.rawPtrRty := Except.ok.inj (hres₁.symm.trans cfg.hres_ptr)
    isplitr; · ipureintro; exact hll1
    isplitl [Hown₁]
    · iexists id₁, ba₁, sz₁, al₁, rty₁
      isplitr; · ipureintro; exact ⟨hres₁, hlay₁, hraw₁, hpos₁, hal₁, hinb₁⟩
      isplitr
      · isplitr
        · ipureintro; refine ⟨?_, (hpres _ hne_nm).trans hloc₁⟩
          rw [hfn', hrty₁_eq]; exact hmfn1
        · iexact Halloc₁
      · iexact Hown₁
    isplitr; · iexact Haddr₁
    iexact Hrest
  · unfold OwnLocalSlot
    simp only [ite_eq_right hdg]
    cases hty : sc.localTy? y with
    | none => exact .rfl
    | some τ_y =>
      cases hpty : sc.localPty? y with
      | none => exact .rfl
      | some pty_y =>
        have info := hwf.localInfo y τ_y hty
        have rfl_p : info.pty = pty_y :=
          Option.some.inj ((hwf.pfLocals_localPty y info.pty info.hmemPf).symm.trans hpty)
        have hne_nm : (⟨mkName y⟩ : LocalName) ≠ ⟨mkName loc⟩ :=
          cssi_mkName_ne_of_pfLocals hwf (rfl_p ▸ info.hmemPf) hmem_loc hne
        cases slot with
        | live v_sym =>
          iintro ⟨%id, %ba, %sz, %al, %rty, %⟨hres, hlay, hpos, hal, hinb⟩, #Hlp, Hown, Hfrac⟩
          iexists id, ba, sz, al, rty
          isplitr; · ipureintro; exact ⟨hres, hlay, hpos, hal, hinb⟩
          isplitr
          · iapply (cssi_localPlace_to_mfn hwf hty hpty hres hfn' (hpres _ hne_nm)); iexact Hlp
          iframe Hown Hfrac
        | dead τ_d =>
          by_cases hsk : Bool.or (y == 0) (decide (y ≤ sc.argCount)) = true
          · simp only [hsk, ↓reduceIte]
            iintro ⟨%hbot, %id, %ba, %sz, %al, %rty, %⟨hres, hlay, hpos, hal, hinb⟩, #Hlp, Hown⟩
            isplitr; · ipureintro; exact hbot
            iexists id, ba, sz, al, rty
            isplitr; · ipureintro; exact ⟨hres, hlay, hpos, hal, hinb⟩
            isplitr
            · iapply (cssi_localPlace_to_mfn hwf hty hpty hres hfn' (hpres _ hne_nm)); iexact Hlp
            iexact Hown
          · simp only [Bool.eq_false_iff.mpr hsk, Bool.false_eq_true, ↓reduceIte]
            iintro %⟨hbot, hnone⟩
            ipureintro
            exact ⟨hbot, (hpres _ hne_nm).trans hnone⟩

private theorem cssi_symHole_comp_ne_local {h : SymHole} {loc : LocalId} {C : SymValCtx}
    (hne : ∀ C₀, h ≠ .localHole loc C₀) :
    ∀ C₁, h.comp C ≠ .localHole loc C₁ := by
  intro C₁ heq
  cases h with
  | localHole y Cy =>
    simp only [SymHole.comp, SymHole.localHole.injEq] at heq
    exact hne Cy (by rw [heq.1])
  | anonHole _ _ => cases heq

private theorem cssi_mem_allBoxDerefPtrPlaces_of_read
    {Ω : SymState} {h : SymHole} {bp : SymPlace} {it : SymTy}
    (hr : h.read? Ω = some (.boxDerefPtr bp it)) :
    bp ∈ Ω.allBoxDerefPtrPlaces := by
  have hctx_mem : ∀ (C : SymValCtx) (v : SymVal),
      C.extract? v = some (.boxDerefPtr bp it) → bp ∈ boxDerefPtrPlacesInVal v := by
    intro C v he; rw [SymValCtx.extract?_eq_some_iff] at he; subst he
    induction C with
    | hole => simp [SymValCtx.plug, boxDerefPtrPlacesInVal]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, boxDerefPtrPlacesInVal] using ih
    | tuple pre _ post ih | variant _ _ _ pre _ post ih
    | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach,
        _root_.true_and, Subtype.exists]
      exact ⟨_, by simp, ih⟩
  simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap]
  cases h with
  | localHole y Cy =>
    simp only [SymHole.read?] at hr
    cases hy : Ω.getLocal? y <;> simp [hy] at hr
    rename_i s; cases s <;> simp at hr; rename_i vy
    exact Or.inl ⟨(y, .live vy), (Ω.getLocal?_eq_some_iff_mem_toList y (.live vy)).mp hy, hctx_mem Cy vy hr⟩
  | anonHole u Cu =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i vu
    exact Or.inr ⟨(u, vu), (Ω.getAnon?_eq_some_iff_mem_toList u vu).mp hu, hctx_mem Cu vu hr⟩

private theorem cssi_resolvePlace_away_from_loc
    {Ω Ω' : SymState} {loc : LocalId}
    (hloc_ne : ∀ y, y ≠ loc → Ω'.getLocal? y = Ω.getLocal? y)
    (han_ext : ∀ u v, Ω.getAnon? u = some v → Ω'.getAnon? u = some v)
    (hbp_away : ∀ bp ∈ Ω.allBoxDerefPtrPlaces, bp.root ≠ .loc loc)
    {p : SymPlace} {h : SymHole} (hres : ResolvePlace Ω p h)
    (hp_ne : p.root ≠ .loc loc) :
    (∀ C, h ≠ .localHole loc C) ∧
      (∀ w, h.read? Ω = some w → h.read? Ω' = some w) ∧
      ResolvePlace Ω' p h := by
  have hread_away : ∀ {h₀ : SymHole} {w : SymVal},
      (∀ C, h₀ ≠ .localHole loc C) → h₀.read? Ω = some w → h₀.read? Ω' = some w := by
    intro h₀ w hne₀ hr₀
    cases h₀ with
    | localHole y Cy =>
      have hy : y ≠ loc := fun he => hne₀ Cy (by rw [he])
      simpa [SymHole.read?, hloc_ne y hy] using hr₀
    | anonHole u Cu =>
      simp only [SymHole.read?] at hr₀ ⊢
      cases hu : Ω.getAnon? u <;> simp [hu] at hr₀
      rw [han_ext u _ hu]; exact hr₀
  induction hres with
  | @loc y vy hlook =>
    have hy : y ≠ loc := fun he => hp_ne (by simp [SymPlace.ofLocal, he])
    refine ⟨fun C he => by injection he with h1 _; exact hy h1, ?_, .loc (by rw [hloc_ne y hy]; exact hlook)⟩
    intro w hr; exact hread_away (fun C he => by injection he with h1 _; exact hy h1) hr
  | fieldTuple hp₀ hr₀ hfid ih =>
    obtain ⟨hne₀, hrd₀, hres₀⟩ := ih hp_ne
    exact ⟨cssi_symHole_comp_ne_local hne₀, fun _ hr => hread_away (cssi_symHole_comp_ne_local hne₀) hr,
      .fieldTuple hres₀ (hrd₀ _ hr₀) hfid⟩
  | fieldVariant hp₀ hr₀ hfid ih =>
    obtain ⟨hne₀, hrd₀, hres₀⟩ := ih hp_ne
    exact ⟨cssi_symHole_comp_ne_local hne₀, fun _ hr => hread_away (cssi_symHole_comp_ne_local hne₀) hr,
      .fieldVariant hres₀ (hrd₀ _ hr₀) hfid⟩
  | indexArray hp₀ hr₀ hidx ih =>
    obtain ⟨hne₀, hrd₀, hres₀⟩ := ih hp_ne
    exact ⟨cssi_symHole_comp_ne_local hne₀, fun _ hr => hread_away (cssi_symHole_comp_ne_local hne₀) hr,
      .indexArray hres₀ (hrd₀ _ hr₀) hidx⟩
  | indexSlice hp₀ hr₀ hidx ih =>
    obtain ⟨hne₀, hrd₀, hres₀⟩ := ih hp_ne
    exact ⟨cssi_symHole_comp_ne_local hne₀, fun _ hr => hread_away (cssi_symHole_comp_ne_local hne₀) hr,
      .indexSlice hres₀ (hrd₀ _ hr₀) hidx⟩
  | derefMut hp₀ hr₀ ih =>
    obtain ⟨hne₀, hrd₀, hres₀⟩ := ih hp_ne
    exact ⟨cssi_symHole_comp_ne_local hne₀, fun _ hr => hread_away (cssi_symHole_comp_ne_local hne₀) hr,
      .derefMut hres₀ (hrd₀ _ hr₀)⟩
  | derefBox hp₀ hr₀ ih =>
    obtain ⟨hne₀, hrd₀, hres₀⟩ := ih hp_ne
    exact ⟨cssi_symHole_comp_ne_local hne₀, fun _ hr => hread_away (cssi_symHole_comp_ne_local hne₀) hr,
      .derefBox hres₀ (hrd₀ _ hr₀)⟩
  | @derefBoxPtr p₀ boxPlace h₀ h_box innerTy inner _ hr₀ _ hrBox ihp ihBox =>
    obtain ⟨_, hrd₀, hres₀⟩ := ihp hp_ne
    have hbp_mem : boxPlace ∈ Ω.allBoxDerefPtrPlaces := cssi_mem_allBoxDerefPtrPlaces_of_read hr₀
    obtain ⟨hneB, hrdB, hresB⟩ := ihBox (hbp_away boxPlace hbp_mem)
    exact ⟨cssi_symHole_comp_ne_local hneB, fun _ hr => hread_away (cssi_symHole_comp_ne_local hneB) hr,
      .derefBoxPtr hres₀ (hrd₀ _ hr₀) hresB (hrdB _ hrBox)⟩

private theorem cssi_dead_or_bot_root_ne_of_resolve_nonBot
    {Ω : SymState} {loc : LocalId} {τ_d : SymTy}
    (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
    {p : SymPlace} {h : SymHole} {w : SymVal}
    (hres : ResolvePlace Ω p h) (hr : h.read? Ω = some w) (hnb : w.isBot = false) :
    p.root ≠ .loc loc := by
  induction hres generalizing w with
  | @loc y vy hlook =>
    intro hroot; simp only [SymPlace.ofLocal] at hroot; injection hroot with rfl_y; subst rfl_y
    rcases hdead with hd | hb
    · rw [hd] at hlook; cases hlook
    · rw [hb] at hlook; cases hlook
      simp only [SymHole.read?, hb, SymValCtx.extract?, Option.some.injEq] at hr
      subst hr; simp [SymVal.isBot] at hnb
  | fieldTuple _ hr₀ _ ih | fieldVariant _ hr₀ _ ih | indexArray _ hr₀ _ ih
  | indexSlice _ hr₀ _ ih | derefMut _ hr₀ ih | derefBox _ hr₀ ih | derefBoxPtr _ hr₀ _ _ ih _ =>
    exact ih hr₀ rfl

private theorem cssi_boxTargetBak_to_mfn
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {fr fr' : StackFrame (BasicMem T)} {Ω Ω' : SymState} {hb : SymHole} {loc : LocalId}
    {pty_loc : PolyTyId}
    (hdom : ∀ y slot, Ω.getLocal? y = some slot →
      ∃ τ_y pty_y, sc.localTy? y = some τ_y ∧ sc.localPty? y = some pty_y ∧ (y, pty_y) ∈ ctx.pf.locals)
    (hmem_loc : (loc, pty_loc) ∈ ctx.pf.locals)
    (hfn' : fr'.func = ctx.mfn)
    (hpres : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z)
    (hne_loc : ∀ C, hb ≠ .localHole loc C)
    (hread_some : (hb.read? Ω).isSome = true)
    (han_ext : ∀ u v, Ω.getAnon? u = some v → Ω'.getAnon? u = some v) :
    boxTargetBak sc.env fr sc.localPty? Ω hb ⊢@{IProp GF}
      boxTargetBak sc.env fr' sc.localPty? Ω' hb := by
  cases hb with
  | anonHole u C =>
    simp only [boxTargetBak, SymHole.read?] at hread_some ⊢
    cases hu : Ω.getAnon? u <;> simp [hu] at hread_some
    iintro _; ipureintro; simp [han_ext u _ hu]
  | localHole y C =>
    have hy_ne : y ≠ loc := fun he => hne_loc C (by rw [he])
    simp only [SymHole.read?] at hread_some
    cases hy : Ω.getLocal? y <;> simp [hy] at hread_some
    obtain ⟨τ_y, pty_y, hty_y, hpty_y, hmem_y⟩ := hdom y _ hy
    have hne_nm : (⟨mkName y⟩ : LocalName) ≠ ⟨mkName loc⟩ :=
      cssi_mkName_ne_of_pfLocals hwf hmem_y hmem_loc hy_ne
    simp only [boxTargetBak, hpty_y]
    iintro ⟨%id, %ba, %sz, %al, %rty, %⟨hres, hlay⟩, #Hlp⟩
    iexists id, ba, sz, al, rty
    isplitr; · ipureintro; exact ⟨hres, hlay⟩
    iapply (cssi_localPlace_to_mfn hwf hty_y hpty_y hres hfn' (hpres _ hne_nm)); iexact Hlp

/-- Transport `BoxDerefPtrCoherence` across `StorageLive loc τ_d` when `loc` is `.dead τ_d` or `.live (.bot τ_d)`. -/
theorem cssi_boxDerefPtrCoherence_storageLive
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {fr fr' : StackFrame (BasicMem T)}
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {Ω : SymState} {loc : LocalId} {τ_d : SymTy} {pty_loc : PolyTyId}
    (hdom : ∀ y slot, Ω.getLocal? y = some slot →
      ∃ τ_y pty_y, sc.localTy? y = some τ_y ∧ sc.localPty? y = some pty_y ∧ (y, pty_y) ∈ ctx.pf.locals)
    (hdead : Ω.getLocal? loc = some (.dead τ_d) ∨ Ω.getLocal? loc = some (.live (.bot τ_d)))
    (hmem_loc : (loc, pty_loc) ∈ ctx.pf.locals)
    (hfn' : fr'.func = ctx.mfn)
    (hpres : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z) :
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc llbcAnon (Ω.storageLive loc τ_d) := by
  let Ω' := Ω.storageLive loc τ_d
  have hloc_ne : ∀ y, y ≠ loc → Ω'.getLocal? y = Ω.getLocal? y := fun y hy =>
    SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hy)
  have hsub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := by
    intro bp hmem
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hmem ⊢
    rcases hmem with ⟨⟨y, s⟩, hy, hbp⟩ | han
    · have hy' := (Ω'.getLocal?_eq_some_iff_mem_toList y s).mpr hy
      by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω', SymState.storageLive] at hy'
        rw [SymState.getLocal?_setLocal_self] at hy'; injection hy' with hs; subst hs
        simp [boxDerefPtrPlacesInVal] at hbp
      · rw [hloc_ne y hyx] at hy'
        exact Or.inl ⟨(y, s), (Ω.getLocal?_eq_some_iff_mem_toList y s).mp hy', hbp⟩
    · exact Or.inr han
  unfold BoxDerefPtrCoherence
  iintro ⟨%halive, #Hlist⟩
  have hbp_away : ∀ bp ∈ Ω.allBoxDerefPtrPlaces, bp.root ≠ .loc loc := fun bp hbp => by
    obtain ⟨hb₀, in₀, hr₀, hrd₀⟩ := halive bp hbp
    exact cssi_dead_or_bot_root_ne_of_resolve_nonBot hdead hr₀ hrd₀ rfl
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hmem' => by
    have hmem := hsub bp hmem'
    obtain ⟨hb, inner, hres, hread⟩ := halive bp hmem
    obtain ⟨_, hrd, hres'⟩ := cssi_resolvePlace_away_from_loc hloc_ne (fun _ _ h => h) hbp_away hres (hbp_away bp hmem)
    exact ⟨hb, inner, hres', hrd _ hread⟩
  isplitr; · ipureintro; exact halive'
  have hstep : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces,
      ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh sc.env fr sc.localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
        BoxDerefPtrTargetCoh sc.env fr' sc.localPty? llbcLoc llbcAnon Ω' bp := by
    intro bp hmem'
    have hmem := hsub bp hmem'
    iintro #HL
    icases (BigSepL.bigSepL_mem (PROP := IProp GF) hmem) $$ HL with #Hbp
    unfold BoxDerefPtrTargetCoh
    icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
    obtain ⟨hne_hb, hrd_hb, hres'⟩ :=
      cssi_resolvePlace_away_from_loc hloc_ne (fun _ _ h => h) hbp_away hres (hbp_away bp hmem)
    have hraw' : ∀ h_src it, h_src.read? Ω' = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr) := by
      intro h_src it hrs
      refine hraw h_src it ?_
      cases h_src with
      | anonHole _ _ => exact hrs
      | localHole y Cy =>
        by_cases hyx : y = loc
        · subst hyx; dsimp only [Ω', SymState.storageLive] at hrs
          simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hrs
          cases Cy <;> simp [SymValCtx.extract?] at hrs
        · simpa [SymHole.read?, hloc_ne y hyx] using hrs
    iexists hb, inner, p_heap, inner_v
    isplitr; · ipureintro; exact ⟨hres', hrd_hb _ hread, hll_hb, hraw'⟩
    iapply (cssi_boxTargetBak_to_mfn (Ω' := Ω') hwf hdom hmem_loc hfn' hpres hne_hb (by simp [hread]) (fun _ _ h => h))
    iexact Hbak
  have hmem_all : ∀ (xs : List SymPlace),
      (∀ bp ∈ xs,
        ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh sc.env fr sc.localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
          BoxDerefPtrTargetCoh sc.env fr' sc.localPty? llbcLoc llbcAnon Ω' bp) →
      ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh sc.env fr sc.localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
        ([∗list] q ∈ xs, BoxDerefPtrTargetCoh sc.env fr' sc.localPty? llbcLoc llbcAnon Ω' q) := by
    intro xs hxs; induction xs with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons x xs ih =>
      iintro #HL; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr
      · iapply (hxs x (.head _)); iexact HL
      · iapply (ih (fun z hz => hxs z (.tail _ hz))); iexact HL
  iapply (hmem_all Ω'.allBoxDerefPtrPlaces hstep); iexact Hlist

private theorem cssi_noAliased_ofLocal_away
    {Ω : SymState} {loc : LocalId}
    (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true) :
    ∀ bp ∈ Ω.allBoxDerefPtrPlaces, bp.root ≠ .loc loc := by
  intro bp hbp hroot
  have hnot_pay : (SymPlace.ofLocal loc).isStrictBoxDerefPayloadOf bp = false := by
    simp [SymPlace.isStrictBoxDerefPayloadOf, SymPlace.ofLocal]
  have hf := noAliasedBoxDerefPtr_rejects_alias hbp (by simpa [SymPlace.ofLocal] using hroot.symm) hnot_pay
  rw [hbox] at hf; cases hf

/-- Transport `BoxDerefPtrCoherence` across `StorageDead` (`killLocal` OR `allocAnon` + `killLocal`). -/
theorem cssi_boxDerefPtrCoherence_storageDead
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {fr fr' : StackFrame (BasicMem T)}
    {llbcLoc : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω₁ : SymState} {loc : LocalId} {τ : SymTy} {pty_loc : PolyTyId} {v_loc : SymVal}
    (hdom : ∀ y slot, Ω.getLocal? y = some slot →
      ∃ τ_y pty_y, sc.localTy? y = some τ_y ∧ sc.localPty? y = some pty_y ∧ (y, pty_y) ∈ ctx.pf.locals)
    (hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true)
    (hget : Ω.getLocal? loc = some (.live v_loc))
    (hmem_loc : (loc, pty_loc) ∈ ctx.pf.locals)
    (hfn' : fr'.func = ctx.mfn)
    (hpres : ∀ z : LocalName, z ≠ ⟨mkName loc⟩ → fr'.locals.get z = fr.locals.get z)
    (hmode : (Ω₁ = Ω.setLocal loc (.dead τ) ∧ llbcAnon' = llbcAnon) ∨
      (∃ u, Ω.getAnon? u = none ∧ Ω₁ = (Ω.setAnon u v_loc).setLocal loc (.dead τ) ∧
        llbcAnon' = fun w => if w = u then llbcLoc loc else llbcAnon w)) :
    let llbcLoc' := fun y => if y = loc then .bot else llbcLoc y
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' llbcAnon' Ω₁ := by
  intro llbcLoc'
  have hbp_away := cssi_noAliased_ofLocal_away hbox
  have hloc_ne : ∀ y, y ≠ loc → Ω₁.getLocal? y = Ω.getLocal? y := by
    intro y hy
    rcases hmode with ⟨rfl, _⟩ | ⟨u, _, rfl, _⟩ <;>
      exact SymState.getLocal?_setLocal_ne _ _ (Ne.symm hy)
  have han_ext : ∀ u₀ v₀, Ω.getAnon? u₀ = some v₀ → Ω₁.getAnon? u₀ = some v₀ := by
    intro u₀ v₀ hu₀
    rcases hmode with ⟨rfl, _⟩ | ⟨u, hnone, rfl, _⟩
    · exact hu₀
    · have hne : u₀ ≠ u := fun he => by subst he; rw [hnone] at hu₀; cases hu₀
      change ((Ω.setAnon u v_loc).getAnon? u₀) = some v₀
      rw [SymState.getAnon?_setAnon_ne Ω v_loc (Ne.symm hne)]; exact hu₀
  have hsub : ∀ bp ∈ Ω₁.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := by
    intro bp hmem
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hmem ⊢
    rcases hmem with ⟨⟨y, s⟩, hy, hbp⟩ | ⟨⟨u₀, v₀⟩, hu₀, hbp⟩
    · have hy' := (Ω₁.getLocal?_eq_some_iff_mem_toList y s).mpr hy
      by_cases hyx : y = loc
      · subst hyx
        rcases hmode with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
          (rw [SymState.getLocal?_setLocal_self] at hy'; injection hy' with hs; subst hs; cases hbp)
      · rw [hloc_ne y hyx] at hy'
        exact Or.inl ⟨(y, s), (Ω.getLocal?_eq_some_iff_mem_toList y s).mp hy', hbp⟩
    · rcases hmode with ⟨rfl, _⟩ | ⟨u, _, rfl, _⟩
      · exact Or.inr ⟨(u₀, v₀), hu₀, hbp⟩
      · have hu' := ((Ω.setAnon u v_loc).getAnon?_eq_some_iff_mem_toList u₀ v₀).mpr hu₀
        by_cases huu : u₀ = u
        · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; injection hu' with hv; subst hv
          exact Or.inl ⟨(loc, .live v_loc), (Ω.getLocal?_eq_some_iff_mem_toList loc _).mp hget, hbp⟩
        · rw [SymState.getAnon?_setAnon_ne Ω v_loc (Ne.symm huu)] at hu'
          exact Or.inr ⟨(u₀, v₀), (Ω.getAnon?_eq_some_iff_mem_toList u₀ v₀).mp hu', hbp⟩
  unfold BoxDerefPtrCoherence
  iintro ⟨%halive, #Hlist⟩
  have halive' : Ω₁.boxDerefPtrsAlive := fun bp hmem' => by
    have hmem := hsub bp hmem'
    obtain ⟨hb, inner, hres, hread⟩ := halive bp hmem
    obtain ⟨_, hrd, hres'⟩ := cssi_resolvePlace_away_from_loc hloc_ne han_ext hbp_away hres (hbp_away bp hmem)
    exact ⟨hb, inner, hres', hrd _ hread⟩
  isplitr; · ipureintro; exact halive'
  have hstep : ∀ bp ∈ Ω₁.allBoxDerefPtrPlaces,
      ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh sc.env fr sc.localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
        BoxDerefPtrTargetCoh sc.env fr' sc.localPty? llbcLoc' llbcAnon' Ω₁ bp := by
    intro bp hmem'
    have hmem := hsub bp hmem'
    iintro #HL
    icases (BigSepL.bigSepL_mem (PROP := IProp GF) hmem) $$ HL with #Hbp
    unfold BoxDerefPtrTargetCoh
    icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
    obtain ⟨hne_hb, hrd_hb, hres'⟩ :=
      cssi_resolvePlace_away_from_loc hloc_ne han_ext hbp_away hres (hbp_away bp hmem)
    have hll_hb' : holeLLBCVal? llbcLoc' llbcAnon' hb = some (.box p_heap inner_v) := by
      cases hb with
      | localHole y Cy =>
        have hy : y ≠ loc := fun he => hne_hb Cy (by rw [he])
        simpa [holeLLBCVal?, llbcLoc', hy] using hll_hb
      | anonHole u₀ Cu =>
        rcases hmode with ⟨_, rfl⟩ | ⟨u, hnone, _, rfl⟩
        · exact hll_hb
        · have hne_u : u₀ ≠ u := fun he => by
            subst he; simp only [SymHole.read?, hnone] at hread; cases hread
          simpa [holeLLBCVal?, hne_u] using hll_hb
    have hraw' : ∀ h_src it, h_src.read? Ω₁ = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
      intro h_src it hrs
      cases h_src with
      | localHole y Cy =>
        by_cases hyx : y = loc
        · subst hyx
          rcases hmode with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
            (simp [SymHole.read?, SymState.getLocal?_setLocal_self] at hrs)
        · have hrs₀ : (SymHole.localHole y Cy).read? Ω = some (.boxDerefPtr bp it) := by
            simpa [SymHole.read?, hloc_ne y hyx] using hrs
          simpa [holeLLBCVal?, llbcLoc', hyx] using hraw _ it hrs₀
      | anonHole u₀ Cu =>
        rcases hmode with ⟨rfl, rfl⟩ | ⟨u, _, rfl, rfl⟩
        · exact hraw (.anonHole u₀ Cu) it hrs
        · by_cases huu : u₀ = u
          · subst huu
            simp only [SymHole.read?] at hrs
            change (match (Ω.setAnon u₀ v_loc).getAnon? u₀ with | some v => Cu.extract? v | none => none) = _ at hrs
            rw [SymState.getAnon?_setAnon_self] at hrs
            have hrs₀ : (SymHole.localHole loc Cu).read? Ω = some (.boxDerefPtr bp it) := by
              simpa [SymHole.read?, hget] using hrs
            simpa [holeLLBCVal?] using hraw _ it hrs₀
          · simp only [SymHole.read?] at hrs
            change (match (Ω.setAnon u v_loc).getAnon? u₀ with | some v => Cu.extract? v | none => none) = _ at hrs
            rw [SymState.getAnon?_setAnon_ne Ω v_loc (Ne.symm huu)] at hrs
            have hrs₀ : (SymHole.anonHole u₀ Cu).read? Ω = some (.boxDerefPtr bp it) := by
              simp only [SymHole.read?]; exact hrs
            simpa [holeLLBCVal?, huu] using hraw (.anonHole u₀ Cu) it hrs₀
    iexists hb, inner, p_heap, inner_v
    isplitr; · ipureintro; exact ⟨hres', hrd_hb _ hread, hll_hb', hraw'⟩
    iapply (cssi_boxTargetBak_to_mfn (Ω' := Ω₁) hwf hdom hmem_loc hfn' hpres hne_hb (by simp [hread]) han_ext)
    iexact Hbak
  have hmem_all : ∀ (xs : List SymPlace),
      (∀ bp ∈ xs,
        ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh sc.env fr sc.localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
          BoxDerefPtrTargetCoh sc.env fr' sc.localPty? llbcLoc' llbcAnon' Ω₁ bp) →
      ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh sc.env fr sc.localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
        ([∗list] q ∈ xs, BoxDerefPtrTargetCoh sc.env fr' sc.localPty? llbcLoc' llbcAnon' Ω₁ q) := by
    intro xs hxs; induction xs with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons x xs ih =>
      iintro #HL; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr
      · iapply (hxs x (.head _)); iexact HL
      · iapply (ih (fun z hz => hxs z (.tail _ hz))); iexact HL
  iapply (hmem_all Ω₁.allBoxDerefPtrPlaces hstep); iexact Hlist

/-- Pure properties of `SymVal.isPlainOrBot = true`: zero loans, zero borrows, zero `.symB`. -/
theorem cssi_isPlainOrBot_props {v : SymVal} (hp : v.isPlainOrBot = true) :
    v.hasLoans = false ∧ v.hasBorrows = false ∧ v.hasNoLoansOrBorrows = true ∧
      v.hasNoSymB = true ∧ v.hasOuterLoan = false := by
  have hcore : v.hasLoans = false ∧ v.hasBorrows = false ∧ v.hasNoSymB = true := by
    induction v using SymVal.ind with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ | bot _ =>
      exact ⟨by rw [SymVal.hasLoans.eq_def], by rw [SymVal.hasBorrows.eq_def], by rw [SymVal.hasNoSymB.eq_def]⟩
    | box inner ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by rw [SymVal.isPlainOrBot.eq_def] at hp; exact hp)
      exact ⟨by rw [SymVal.hasLoans.eq_def]; exact h1,
             by rw [SymVal.hasBorrows.eq_def]; exact h2,
             by rw [SymVal.hasNoSymB.eq_def]; simpa [SymVal.hasNoSymB] using h3⟩
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.isPlainOrBot.eq_def] at hp
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hp
      refine ⟨?_, ?_, ?_⟩
      · rw [SymVal.hasLoans.eq_def]
        simp only [List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨f, hf⟩; exact (ih f hf (hp ⟨f, hf⟩)).1
      · rw [SymVal.hasBorrows.eq_def]
        simp only [List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨f, hf⟩; exact (ih f hf (hp ⟨f, hf⟩)).2.1
      · rw [SymVal.hasNoSymB.eq_def]
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach,
          true_implies, Bool.not_eq_false]
        intro ⟨f, hf⟩
        have h3 := (ih f hf (hp ⟨f, hf⟩)).2.2
        simpa [SymVal.hasNoSymB] using h3
    | _ => rw [SymVal.isPlainOrBot.eq_def] at hp; cases hp
  have hnoLB : v.hasNoLoansOrBorrows = true := by
    simp [SymVal.hasNoLoansOrBorrows, hcore.1, hcore.2.1]
  have hnoOut_aux : ∀ w : SymVal, w.hasLoans = false → w.hasOuterLoan = false := by
    intro w hw; induction w using SymVal.ind with
    | loanMut _ _ | loanShr _ _ _ => rw [SymVal.hasLoans.eq_def] at hw; cases hw
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.hasLoans.eq_def] at hw
      simp only [List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hw
      simp only [SymVal.hasOuterLoan, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨f, hf⟩; exact ih f hf (hw ⟨f, hf⟩)
    | _ => simp [SymVal.hasOuterLoan]
  exact ⟨hcore.1, hcore.2.1, hnoLB, hcore.2.2, hnoOut_aux v hcore.1⟩

private theorem cssi_no_symBTy_of_hasNoSymB {w : SymVal} {σ : SymId} {τ : SymTy}
    (hno : w.hasNoSymB = true) (hsw : symValContainsSymBTy σ τ w) : False := by
  induction hsw with
  | symB => rw [SymVal.hasNoSymB.eq_def] at hno; cases hno
  | box _ ih | borrowMut _ ih | loanShr _ ih =>
    rw [SymVal.hasNoSymB.eq_def] at hno; exact ih (by simpa [SymVal.hasNoSymB] using hno)
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    rw [SymVal.hasNoSymB.eq_def] at hno
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach,
      true_implies, Bool.not_eq_false] at hno
    exact ih (by simpa [SymVal.hasNoSymB] using hno ⟨_, hm⟩)

private theorem cssi_containsSymB_false_of_hasNoSymB {w : SymVal}
    (hno : w.hasNoSymB = true) (σ : SymId) : w.containsSymB σ = false := by
  induction w using SymVal.ind with
  | symB _ _ => rw [SymVal.hasNoSymB.eq_def] at hno; cases hno
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [SymVal.hasNoSymB.eq_def] at hno
    simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using hno)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasNoSymB.eq_def] at hno
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach,
      true_implies, Bool.not_eq_false] at hno
    simp only [SymVal.containsSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (by simpa [SymVal.hasNoSymB] using hno ⟨f, hf⟩)
  | _ => simp [SymVal.containsSymB]

private theorem cssi_containsLoan_false_of_plain {w : SymVal}
    (hp : w.isPlainOrBot = true) (ℓ : LLBC.Loan) : w.containsLoan ℓ = false := by
  induction w using SymVal.ind with
  | box _ ih =>
    rw [SymVal.isPlainOrBot.eq_def] at hp
    simpa [SymVal.containsLoan] using ih hp
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.isPlainOrBot.eq_def] at hp
    simp only [List.all_eq_true, List.mem_attach, true_implies] at hp
    simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (hp ⟨f, hf⟩)
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ | bot _ =>
    simp [SymVal.containsLoan]
  | _ => rw [SymVal.isPlainOrBot.eq_def] at hp; cases hp

private theorem cssi_plainOrBot_fracSums_zero
    {ownsSnap : LLBC.Loan → Bool} {L : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv}
    (F : BorShrFracMap) (ℓ : LLBC.Loan) {v : SymVal} (hp : v.isPlainOrBot = true) :
    valShrFracSum ownsSnap L F ℓ v = 0 ∧
      valSymBShrFracSum ownsSnap Γ_symB L ℓ v = 0 ∧
      valResFracSum ownsSnap L F ℓ v = 0 := by
  obtain ⟨_, _, hnoLB, hnsb, _⟩ := cssi_isPlainOrBot_props hp
  have hbotLB : (SymVal.bot .unit).hasNoLoansOrBorrows = true := by
    simp [SymVal.hasNoLoansOrBorrows]; exact ⟨by rw [SymVal.hasLoans.eq_def], by rw [SymVal.hasBorrows.eq_def]⟩
  have hbotSB : (SymVal.bot .unit).hasNoSymB = true := by rw [SymVal.hasNoSymB.eq_def]
  have hinv := cspi_plug_noLB_shr_invariance (ownsSnap := ownsSnap) (L := L) (Γ_symB := Γ_symB)
    .hole F rfl hnoLB hnsb (v_new := .bot .unit) hbotLB hbotSB
  have hs := hinv.1 ℓ
  dsimp only [SymValCtx.plug, BorShrFracMap.plugCtx] at hs
  refine ⟨hs.1.symm.trans ?_, hs.2.2.symm.trans ?_, hs.2.1.symm.trans ?_⟩ <;>
    simp [valShrFracSum, valSymBShrFracSum, valResFracSum]

private theorem cssi_no_loanShr_in_plain {v : SymVal} {C : SymValCtx} {ℓ : LLBC.Loan} {sn : SymVal}
    (hnl : v.hasLoans = false) (hex : C.extract? v = some (.loanShr ℓ sn)) : False := by
  rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
  have hm : ℓ ∈ shrLoansInVal (C.plug (.loanShr ℓ sn)) :=
    (shrLoansInVal_plug_perm C (.loanShr ℓ sn)).mem_iff.mpr
      (List.mem_append_right _ ((mem_shrLoansInVal_iff ℓ _).mpr (by rw [SymVal.containsLoanShr.eq_def]; simp)))
  have hc := (mem_shrLoansInVal_iff ℓ _).mp hm
  have hl : ∀ w : SymVal, w.containsLoanShr ℓ = true → w.hasLoans = true := by
    intro w hw; induction w using SymVal.ind with
    | loanShr _ _ => rw [SymVal.hasLoans.eq_def]
    | box _ ih | borrowMut _ _ ih =>
      rw [SymVal.hasLoans.eq_def]; exact ih (by rw [SymVal.containsLoanShr.eq_def] at hw; exact hw)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoanShr.eq_def] at hw
      simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hw
      rcases hw with ⟨f, hf, hcf⟩
      rw [SymVal.hasLoans.eq_def]
      simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨f, hf, ih f hf hcf⟩
    | _ => rw [SymVal.containsLoanShr.eq_def] at hw; cases hw
  have htrue := hl _ hc
  rw [hnl] at htrue; cases htrue

private theorem cssi_no_loanMut_in_plain {v : SymVal} {ℓ : LLBC.Loan} {ty_m : SymTy}
    (hnl : v.hasLoans = false) (hm : SymValHasLoanMutAt ℓ ty_m v) : False := by
  have hl : v.hasLoans = true := by
    clear hnl
    induction hm with
    | loanMut | loanShr _ _ => rw [SymVal.hasLoans.eq_def]
    | borrowMut _ ih | box _ ih => rw [SymVal.hasLoans.eq_def]; exact ih
    | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
      rw [SymVal.hasLoans.eq_def]
      simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hmem, ih⟩
  rw [hnl] at hl; cases hl

private theorem cssi_no_borrowShr_in_noBor {v : SymVal} {ℓ : LLBC.Loan}
    (hnb : v.hasBorrows = false) (hc : symValContainsBorrowShrLeaf ℓ v) : False := by
  induction hc with
  | borrowShr | borrowMut _ _ => rw [SymVal.hasBorrows.eq_def] at hnb; cases hnb
  | box _ ih | loanShr _ ih =>
    rw [SymVal.hasBorrows.eq_def] at hnb; exact ih hnb
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    rw [SymVal.hasBorrows.eq_def] at hnb
    simp only [List.any_eq_false, List.mem_attach, true_implies] at hnb
    exact ih (Bool.eq_false_iff.mpr (hnb ⟨_, hm⟩))

private theorem cssi_no_borrowMut_in_noBor {v : SymVal} {ℓ : LLBC.Loan}
    (hnb : v.hasBorrows = false) (hc : v.containsBorrowMut ℓ = true) : False := by
  induction v using SymVal.ind with
  | borrowMut _ _ _ => rw [SymVal.hasBorrows.eq_def] at hnb; cases hnb
  | box _ ih | loanShr _ _ ih =>
    exact ih (by rw [SymVal.hasBorrows.eq_def] at hnb; exact hnb)
      (by rw [SymVal.containsBorrowMut.eq_def] at hc; exact hc)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasBorrows.eq_def] at hnb
    rw [SymVal.containsBorrowMut.eq_def] at hc
    simp only [List.any_eq_false, List.mem_attach, true_implies] at hnb
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hcf⟩
    exact ih f hf (Bool.eq_false_iff.mpr (hnb ⟨f, hf⟩)) hcf
  | _ => rw [SymVal.containsBorrowMut.eq_def] at hc; cases hc

private theorem cssi_no_borrowRes_in_noBor {v : SymVal} {ℓ : LLBC.Loan}
    (hnb : v.hasBorrows = false) (hc : v.containsBorrowRes ℓ = true) : False := by
  induction v using SymVal.ind with
  | borrowRes _ _ => rw [SymVal.hasBorrows.eq_def] at hnb; cases hnb
  | borrowMut _ _ _ => rw [SymVal.hasBorrows.eq_def] at hnb; cases hnb
  | box _ ih | loanShr _ _ ih =>
    exact ih (by rw [SymVal.hasBorrows.eq_def] at hnb; exact hnb)
      (by rw [SymVal.containsBorrowRes.eq_def] at hc; exact hc)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasBorrows.eq_def] at hnb
    rw [SymVal.containsBorrowRes.eq_def] at hc
    simp only [List.any_eq_false, List.mem_attach, true_implies] at hnb
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hcf⟩
    exact ih f hf (Bool.eq_false_iff.mpr (hnb ⟨f, hf⟩)) hcf
  | _ => rw [SymVal.containsBorrowRes.eq_def] at hc; cases hc

private theorem cssi_no_borrowShrTy_in_noBor {v : SymVal} {ℓ : LLBC.Loan} {ty_b : SymTy}
    (hnb : v.hasBorrows = false) (hc : symValContainsBorrowShrTy ℓ ty_b v) : False := by
  induction hc with
  | borrowShr | borrowMut _ _ => simp [SymVal.hasBorrows] at hnb
  | box _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasBorrows] using hnb)
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb
    exact ih (Bool.eq_false_iff.mpr (hnb ⟨_, hm⟩))

private theorem cssi_no_borrowResTy_in_noBor {v : SymVal} {ℓ : LLBC.Loan} {ty_b : SymTy}
    (hnb : v.hasBorrows = false) (hc : symValContainsBorrowResTy ℓ ty_b v) : False := by
  induction hc with
  | borrowRes | borrowMut _ _ => simp [SymVal.hasBorrows] at hnb
  | box _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasBorrows] using hnb)
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb
    exact ih (Bool.eq_false_iff.mpr (hnb ⟨_, hm⟩))

private theorem cssi_no_sym_in_plain {v : SymVal} (hno : ∀ σ, v.containsSym σ = false) :
    ∀ {σ τ'}, symValContainsSymTy σ τ' v → False := by
  intro σ τ' h; induction h with
  | sym => have := hno σ; simp [SymVal.containsSym] at this
  | box _ ih | borrowMut _ ih | loanShr _ ih =>
    exact ih (fun s => by simpa [SymVal.containsSym] using hno s)
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    exact ih (fun s => by
      have hs := hno s
      simp only [SymVal.containsSym, List.any_eq_false, List.mem_attach, true_implies] at hs
      exact Bool.eq_false_iff.mpr (hs ⟨_, hm⟩))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem cssi_evalSymVal_withGhost_of_hole_tr
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω₁ Ω₂ : SymState}
    (extLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (hfind : ∀ {ℓ t_loan snap},
      findLoanShr? Ω₁ ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω₂ ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω₂ = some (.loanShr ℓ snap)) :
    ∀ {vals : SymValEnv sc.ctx} {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.withGhostStaticLoans extLoans) vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₂.withGhostStaticLoans extLoans) vals v τ a := by
  intro vals
  refine cspi_evalSymVal_congr_loanShr_pres ?_ ?_ (fun _ _ _ h => h) (fun _ _ _ h => h)
  · intro ℓ t₁ snap hf₁ ht₁ hr₁
    have hf₀ : findLoanShr? Ω₁ ℓ = some t₁ :=
      (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₁ extLoans ℓ ht₁).mp hf₁
    have hr₀ : t₁.read? Ω₁ = some (.loanShr ℓ snap) :=
      (SymState.withGhostStaticLoans_readTarget_read? Ω₁ extLoans ht₁).symm.trans hr₁
    obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hfind hf₀ ht₁ hr₀
    exact ⟨t₂,
      (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₂ extLoans ℓ ht₂).mpr hf₂,
      ht₂,
      (SymState.withGhostStaticLoans_readTarget_read? Ω₂ extLoans ht₂).trans hr₂⟩
  · intro ℓ ty_s _ hs
    dsimp only [SymState.getStaticLoan?, SymState.withGhostStaticLoans] at hs ⊢
    rw [hstat]; exact hs

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Full 20-conjunct Phase-2 `CharonStateInterp` re-assembly for Mode A (`StorageLive` / plain
    `StorageDead`): `Ω.getLocal? loc = some s_old`, `Ω₂ = Ω.setLocal loc s_new` where both
    `s_old` and `s_new` are `.dead _` or `.live v` with `v.isPlainOrBot = true` (and `s_new` adds
    no new symbols). -/
theorem cssi_reassemble_stateInterp_localSlot_plain
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr' : StackFrame (BasicMem T))
    {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {loc : LocalId} {s_old s_new : LocalSlot}
    {F_loc' : LocalId → BorShrFracMap} {llbcLoc' : LocalId → LLBCVal}
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (_hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext (Ω.setLocal loc s_new))
    (hget : Ω.getLocal? loc = some s_old)
    (hold_pl : match s_old with | .dead _ => True | .live v => v.isPlainOrBot = true)
    (hnew_pl : match s_new with
      | .dead _ => True
      | .live v => v.isPlainOrBot = true ∧ ∀ σ, v.containsSym σ = false)
    (hF_ne : ∀ y, y ≠ loc → F_loc' y = wit.F_loc y)
    (hcoh₁ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (hleaf₁ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hls₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (has₁ : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsbf₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfaf₁ : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextP₁ : extPinHook Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' (Ω.setLocal loc s_new) -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' wit.llbcAnon (Ω.setLocal loc s_new) -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr' (Ω.setLocal loc s_new) env_exec extPinHook := by
  let Ω₂ := Ω.setLocal loc s_new
  have hslot_no_loans : ∀ (s : LocalSlot),
      (match s with | .dead _ => True | .live v => v.isPlainOrBot = true) →
      ∀ v, s = .live v → v.hasLoans = false ∧ v.hasBorrows = false ∧ v.hasNoSymB = true := by
    intro s hs v rfl; obtain ⟨h1, h2, _, h4, _⟩ := cssi_isPlainOrBot_props hs; exact ⟨h1, h2, h4⟩
  have hhost_shr_iff : ∀ ℓ, SymHoleHostedLoanShr Ω₂ ℓ ↔ SymHoleHostedLoanShr Ω ℓ := by
    intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨u, Cu⟩, sn, hr⟩
    · by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω₂] at hr; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
        cases s_new with
        | dead _ => simp at hr
        | live vn => exact False.elim (cssi_no_loanShr_in_plain (cssi_isPlainOrBot_props hnew_pl.1).1 hr)
      · exact ⟨.localHole y Cy, sn, by simpa [Ω₂, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, sn, hr⟩
    · by_cases hyx : y = loc
      · subst hyx; simp only [SymHole.read?, hget] at hr
        cases s_old with
        | dead _ => simp at hr
        | live vo => exact False.elim (cssi_no_loanShr_in_plain (cssi_isPlainOrBot_props hold_pl).1 hr)
      · exact ⟨.localHole y Cy, sn, by simpa [Ω₂, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, sn, hr⟩
  have hhost_mut_iff : ∀ ℓ, SymHoleHostedLoanMut Ω₂ ℓ ↔ SymHoleHostedLoanMut Ω ℓ := by
    intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨u, Cu⟩, ty_m, hr⟩
    · by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω₂] at hr; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
        cases s_new with
        | dead _ => simp at hr
        | live vn =>
          exact False.elim (cssi_no_loanMut_in_plain (cssi_isPlainOrBot_props hnew_pl.1).1
            (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cy, hr⟩))
      · exact ⟨.localHole y Cy, ty_m, by simpa [Ω₂, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, ty_m, hr⟩
    · by_cases hyx : y = loc
      · subst hyx; simp only [SymHole.read?, hget] at hr
        cases s_old with
        | dead _ => simp at hr
        | live vo =>
          exact False.elim (cssi_no_loanMut_in_plain (cssi_isPlainOrBot_props hold_pl).1
            (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cy, hr⟩))
      · exact ⟨.localHole y Cy, ty_m, by simpa [Ω₂, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, ty_m, hr⟩
  have hextMut_sub : ∀ ℓ,
      ExtMutInState sc.ext Ω₂ ℓ → ExtMutInState sc.ext Ω ℓ := by
    rintro ℓ ⟨hm, ⟨y, vy, hy, hvy⟩ | han | hab⟩
    · by_cases hyx : y = loc
      · subst hyx; simp only [Ω₂, SymState.getLocal?_setLocal_self] at hy
        cases s_new with
        | dead _ => cases hy
        | live vn =>
          injection hy with h; injection h with h; subst h
          exact False.elim (cssi_no_borrowMut_in_noBor (cssi_isPlainOrBot_props hnew_pl.1).2.1 hvy)
      · simp only [Ω₂, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
        exact ⟨hm, Or.inl ⟨y, vy, hy, hvy⟩⟩
    · exact ⟨hm, Or.inr (Or.inl han)⟩
    · exact ⟨hm, Or.inr (Or.inr hab)⟩
  have hinj₂ : ExtRootLoanMapInj sc.ext Ω₂ sc.sglob wit.L :=
    hinj₁.mono (fun _ _ _ h => h)
      (fun ℓ₀ hp => by
        rcases hp with hs | hst | hm | he
        · exact Or.inl ((hhost_shr_iff ℓ₀).mp hs)
        · exact Or.inr (Or.inl hst)
        · exact Or.inr (Or.inr (Or.inl ((hhost_mut_iff ℓ₀).mp hm)))
        · exact Or.inr (Or.inr (Or.inr (hextMut_sub ℓ₀ he))))
      (fun ℓ₀ hns₀ => by
        rcases hns₀ with h1 | h2 | h3
        · exact Or.inl ((hhost_shr_iff ℓ₀).mp h1)
        · exact Or.inr (Or.inl ((hhost_mut_iff ℓ₀).mp h2))
        · exact Or.inr (Or.inr (hextMut_sub ℓ₀ h3)))
      (fun ℓ₀ hs => (hhost_shr_iff ℓ₀).mp hs)
      (fun _ h => h)
  have hphys_eq : ∀ (owns : LLBC.Loan → Bool) (Lm : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
      stateShrFracSumPhys owns sc.env.krate Ω₂ wit.Γ_symB Lm F_loc' wit.F_anon wit.F_abs ℓ₀ wit.complSyms =
      stateShrFracSumPhys owns sc.env.krate Ω wit.Γ_symB Lm wit.F_loc wit.F_anon wit.F_abs ℓ₀ wit.complSyms := by
    intro owns Lm ℓ₀
    unfold stateShrFracSumPhys; congr 1; congr 1; congr 1
    have hp1 := cspi_extTreeMap_insert_some_perm Ω.locals s_new hget
    have hp2 := cspi_extTreeMap_erase_cons_perm Ω.locals hget
    dsimp only [Ω₂, SymState.setLocal]
    rw [os_rat_perm_sum_eq (hp1.map _), os_rat_perm_sum_eq (hp2.map _)]
    simp only [List.map_cons, List.sum_cons]
    have h00 : (0 : Rat) + 0 = 0 := Rat.zero_add 0
    have hrest : ∀ {f₁ f₂ : LocalId × LocalSlot → Rat},
        (∀ p ∈ (Ω.locals.erase loc).toList, f₁ p = f₂ p) →
        ((Ω.locals.erase loc).toList.map f₁).sum = ((Ω.locals.erase loc).toList.map f₂).sum :=
      fun h => os_rat_sum_eq _ _ _ h
    cases s_new <;> cases s_old
    · congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
    · rename_i _ vo
      have hz := cssi_plainOrBot_fracSums_zero (ownsSnap := owns) (L := Lm) (Γ_symB := wit.Γ_symB)
        (wit.F_loc loc) ℓ₀ hold_pl
      dsimp only; rw [hz.1, hz.2.1, h00]; congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
    · rename_i vn _
      have hz := cssi_plainOrBot_fracSums_zero (ownsSnap := owns) (L := Lm) (Γ_symB := wit.Γ_symB)
        (F_loc' loc) ℓ₀ hnew_pl.1
      dsimp only; rw [hz.1, hz.2.1, h00]; congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
    · rename_i vn vo
      have hz1 := cssi_plainOrBot_fracSums_zero (ownsSnap := owns) (L := Lm) (Γ_symB := wit.Γ_symB)
        (F_loc' loc) ℓ₀ hnew_pl.1
      have hz2 := cssi_plainOrBot_fracSums_zero (ownsSnap := owns) (L := Lm) (Γ_symB := wit.Γ_symB)
        (wit.F_loc loc) ℓ₀ hold_pl
      dsimp only; rw [hz1.1, hz1.2.1, hz2.1, hz2.2.1]; congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
  have hsym_eq : ∀ ℓ_v,
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω₂ wit.Γ_symB F_loc' wit.F_anon wit.F_abs ℓ_v wit.complSyms =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms :=
    fun ℓ_v => hphys_eq _ id ℓ_v
  have hres_eq : ∀ ℓ_v,
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω₂ id F_loc' wit.F_anon wit.F_abs ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v := by
    intro ℓ_v; unfold stateResOnlyFracSum; congr 1; congr 1
    have hp1 := cspi_extTreeMap_insert_some_perm Ω.locals s_new hget
    have hp2 := cspi_extTreeMap_erase_cons_perm Ω.locals hget
    dsimp only [Ω₂, SymState.setLocal]
    rw [os_rat_perm_sum_eq (hp1.map _), os_rat_perm_sum_eq (hp2.map _)]
    simp only [List.map_cons, List.sum_cons]
    have hrest : ∀ {f₁ f₂ : LocalId × LocalSlot → Rat},
        (∀ p ∈ (Ω.locals.erase loc).toList, f₁ p = f₂ p) →
        ((Ω.locals.erase loc).toList.map f₁).sum = ((Ω.locals.erase loc).toList.map f₂).sum :=
      fun h => os_rat_sum_eq _ _ _ h
    cases s_new <;> cases s_old
    · congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
    · rename_i _ vo
      have hz := (cssi_plainOrBot_fracSums_zero (ownsSnap := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
        (L := id) (Γ_symB := wit.Γ_symB) (wit.F_loc loc) ℓ_v hold_pl).2.2
      dsimp only; rw [hz]; congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
    · rename_i vn _
      have hz := (cssi_plainOrBot_fracSums_zero (ownsSnap := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
        (L := id) (Γ_symB := wit.Γ_symB) (F_loc' loc) ℓ_v hnew_pl.1).2.2
      dsimp only; rw [hz]; congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
    · rename_i vn vo
      have hz1 := (cssi_plainOrBot_fracSums_zero (ownsSnap := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
        (L := id) (Γ_symB := wit.Γ_symB) (F_loc' loc) ℓ_v hnew_pl.1).2.2
      have hz2 := (cssi_plainOrBot_fracSums_zero (ownsSnap := fun ℓ => wit.S.ownsSnapFn (wit.L ℓ))
        (L := id) (Γ_symB := wit.Γ_symB) (wit.F_loc loc) ℓ_v hold_pl).2.2
      dsimp only; rw [hz1, hz2]; congr 1; refine hrest fun ⟨y, s⟩ hm => ?_
      have hne : y ≠ loc := fun heq => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [hF_ne y hne]
  have hcontainShr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω₂ ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := by
    intro ℓ_r; constructor <;> rintro (⟨y, vy, hy, hvy⟩ | han | hab)
    · by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
        cases s_new with | dead _ => cases hy | live vn =>
          injection hy with h; injection h with h; subst h
          exact False.elim (cssi_no_borrowShr_in_noBor (cssi_isPlainOrBot_props hnew_pl.1).2.1 hvy)
      · exact Or.inl ⟨y, vy, by simpa [Ω₂, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
    · by_cases hyx : y = loc
      · subst hyx; rw [hget] at hy
        cases s_old with | dead _ => cases hy | live vo =>
          injection hy with h; injection h with h; subst h
          exact False.elim (cssi_no_borrowShr_in_noBor (cssi_isPlainOrBot_props hold_pl).2.1 hvy)
      · exact Or.inl ⟨y, vy, by simpa [Ω₂, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
  have hshadow_tr : ∀ ℓ_root ℓ_phys,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₂ wit.Γ_symB wit.L F_loc' wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms := by
    intro ℓ_root ℓ_phys ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
    refine ⟨⟨fun y vy hy => ?_, fun u vu hu => (ha u vu hu).imp_right (hcontainShr_iff ℓ_root).mpr,
        fun A hA => (hab A hA).imp_right (hcontainShr_iff ℓ_root).mpr,
        hcp.imp_right (hcontainShr_iff ℓ_root).mpr⟩,
      ⟨fun ℓ_v hne hL => by rw [hsym_eq ℓ_v]; exact (hs ℓ_v hne hL).imp_right (hcontainShr_iff ℓ_root).mpr,
       fun ℓ_v hne hL => by rw [hres_eq ℓ_v]; exact hr ℓ_v hne hL⟩⟩
    by_cases hyx : y = loc
    · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
      cases s_new with | dead _ => cases hy | live vn =>
        injection hy with h; injection h with h; subst h
        exact Or.inl (cssi_plainOrBot_fracSums_zero (ownsSnap := wit.S.ownsSnapFn)
          (L := wit.L) (Γ_symB := wit.Γ_symB) (F_loc' y) ℓ_phys hnew_pl.1).2.1
    · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
      exact (hl y vy hy).imp_right (hcontainShr_iff ℓ_root).mpr
  -- `EvalSymVal` & `findLoanShr?` transfer between `Ω` and `Ω₂`!
  have hfind_tr : ∀ {ℓ t_loan snap},
      findLoanShr? Ω ℓ = some t_loan →
      t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω₂ ℓ = some t_loan' ∧
        t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω₂ = some (.loanShr ℓ snap) := by
    intro ℓ t_loan snap hf ht hr
    have hnot_loc : ∀ Cy, t_loan ≠ .symHole (.localHole loc Cy) := by
      intro Cy rfl; simp only [SymReadTarget.read?, SymHole.read?, hget] at hr
      cases s_old with | dead _ => simp at hr | live vo =>
        exact cssi_no_loanShr_in_plain (cssi_isPlainOrBot_props hold_pl).1 hr
    have hr₂ : t_loan.read? Ω₂ = some (.loanShr ℓ snap) := by
      cases t_loan with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | absHole _ _ _ => exact hr
      | symHole h =>
        cases h with
        | anonHole _ _ => exact hr
        | localHole y Cy =>
          have hy : y ≠ loc := fun he => hnot_loc Cy (by rw [he])
          simpa [Ω₂, SymReadTarget.read?, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hy)] using hr
    have hkeys : Ω₂.locals.toList.map Prod.fst = Ω.locals.toList.map Prod.fst :=
      cspi_extTreeMap_keys_eq_of_dom_eq _ _ fun y => by
        simp only [← SymState.getLocal?_eq_some_iff_mem_toList]
        by_cases hy : y = loc
        · subst y; simp [Ω₂, SymState.getLocal?_setLocal_self, hget]
        · simp only [Ω₂, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hy)]
    let g₂ : LocalId → Option SymReadTarget := fun y =>
      match Ω₂.getLocal? y with
      | some (.live vy) => (findLoanShrInVal? ℓ vy).map fun Cy => .symHole (.localHole y Cy)
      | _ => none
    let g₁ : LocalId → Option SymReadTarget := fun y =>
      match Ω.getLocal? y with
      | some (.live vy) => (findLoanShrInVal? ℓ vy).map fun Cy => .symHole (.localHole y Cy)
      | _ => none
    have hmap₂ : Ω₂.locals.toList.findSome? (fun p => g₂ p.1) = (Ω₂.locals.toList.map Prod.fst).findSome? g₂ := by
      generalize Ω₂.locals.toList = xs; induction xs with | nil => rfl | cons _ _ ih => simp [List.findSome?_cons, ih]
    have hmap₁ : Ω.locals.toList.findSome? (fun p => g₁ p.1) = (Ω.locals.toList.map Prod.fst).findSome? g₁ := by
      generalize Ω.locals.toList = xs; induction xs with | nil => rfl | cons _ _ ih => simp [List.findSome?_cons, ih]
    have hg_eq : g₂ = g₁ := funext fun y => by
      by_cases hy : y = loc
      · subst y
        have hg2 : g₂ loc = none := by
          dsimp [g₂, Ω₂]; rw [SymState.getLocal?_setLocal_self]
          cases s_new with
          | dead _ => rfl
          | live vn =>
            dsimp only
            rw [cspi_findLoanShrInVal?_none_of_noLoanShr ℓ
              (os_containsLoanShr_imp_hasLoans_false (cssi_isPlainOrBot_props hnew_pl.1).1 ℓ)]; rfl
        have hg1 : g₁ loc = none := by
          dsimp [g₁]; rw [hget]
          cases s_old with
          | dead _ => rfl
          | live vo =>
            dsimp only
            rw [cspi_findLoanShrInVal?_none_of_noLoanShr ℓ
              (os_containsLoanShr_imp_hasLoans_false (cssi_isPlainOrBot_props hold_pl).1 ℓ)]; rfl
        exact hg2.trans hg1.symm
      · dsimp [g₂, g₁, Ω₂]; rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hy)]
    have hfind_eq : findLoanShr? Ω₂ ℓ = findLoanShr? Ω ℓ := by
      have hcongr : ∀ {α β : Type} {xs : List α} {f₁ f₂ : α → Option β},
          (∀ a ∈ xs, f₁ a = f₂ a) → xs.findSome? f₁ = xs.findSome? f₂ := by
        intro α β xs f₁ f₂ h; induction xs with
        | nil => rfl
        | cons x xs ih => simp only [List.findSome?_cons, h x (.head _), ih (fun a ha => h a (.tail _ ha))]
      unfold findLoanShr?
      rw [hcongr (xs := Ω₂.locals.toList) (f₂ := fun p => g₂ p.1) (fun ⟨_, _⟩ _ => rfl),
          hcongr (xs := Ω.locals.toList) (f₂ := fun p => g₁ p.1) (fun ⟨_, _⟩ _ => rfl),
          hmap₂, hmap₁, hkeys, hg_eq]
      rfl
    exact ⟨t_loan, hfind_eq.trans hf, ht, hr₂⟩
  have hev_tr : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env_exec.vals v τ a :=
    cspi_evalSymVal_congr_loanShr_pres (fun _ _ _ hf ht hr => hfind_tr hf ht hr)
      (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
  have hev_ghost_tr : ∀ {vals : SymValEnv sc.ctx} {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₂.withGhostStaticLoans wit.extShrLoans) vals v τ a :=
    cssi_evalSymVal_withGhost_of_hole_tr (sc := sc) (Ω₁ := Ω) (Ω₂ := Ω₂) wit.extShrLoans rfl hfind_tr
  have hcoh₂ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₂ wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
    { staticSigValid := hcoh₁.staticSigValid
      staticLoansWf := hcoh₁.staticLoansWf
      symCoherent := fun σ τ' hc => by
        refine hcoh₁.symCoherent σ τ' ?_
        rcases hc with ⟨y, vy, hy, hvy⟩ | han
        · by_cases hyx : y = loc
          · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
            cases s_new with | dead _ => cases hy | live vn =>
              injection hy with h; injection h with h; subst h
              exact False.elim (cssi_no_sym_in_plain hnew_pl.2 hvy)
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr han
      symBCoherent := fun σ τ' hc => by
        have hc₁ : SymStateContainsEnvSymBTy Ω σ τ' := by
          rcases hc with ⟨y, vy, hy, hvy⟩ | han | hab
          · by_cases hyx : y = loc
            · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
              cases s_new with | dead _ => cases hy | live vn =>
                injection hy with h; injection h with h; subst h
                exact False.elim (cssi_no_symBTy_of_hasNoSymB (cssi_isPlainOrBot_props hnew_pl.1).2.2.2.1 hvy)
            · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
          · exact Or.inr (Or.inl han)
          · exact Or.inr (Or.inr hab)
        rcases hcoh₁.symBCoherent σ τ' hc₁ with
          ⟨e, a_l1, heq, hgetS, heq_orig, hvis, hev⟩ |
          ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, heq_orig, hgetS, hsl, harr, hlen, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hgetS, heq_orig, hvis, hev_ghost_tr hev⟩
        · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, heq_orig, hgetS, hsl, harr, hlen, hcast, hev_ghost_tr hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hgetS hcs => by
        refine hcoh₁.symBPlainSymCoherent σ_b e σ τ₀ ?_ hgetS hcs
        rcases hcB with ⟨y, vy, hy, hvy⟩ | han | hab
        · by_cases hyx : y = loc
          · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
            cases s_new with | dead _ => cases hy | live vn =>
              injection hy with h; injection h with h; subst h
              rw [cssi_containsSymB_false_of_hasNoSymB (cssi_isPlainOrBot_props hnew_pl.1).2.2.2.1 σ_b] at hvy; cases hvy
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr hab)
      symBInnerCoherent := fun σ_b e hcB hgB => by
        have hcB₁ : Ω.containsSymB σ_b := by
          rcases hcB with ⟨y, vy, hy, hvy⟩ | han | hab
          · by_cases hyx : y = loc
            · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
              cases s_new with | dead _ => cases hy | live vn =>
                injection hy with h; injection h with h; subst h
                rw [cssi_containsSymB_false_of_hasNoSymB (cssi_isPlainOrBot_props hnew_pl.1).2.2.2.1 σ_b] at hvy; cases hvy
            · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
          · exact Or.inr (Or.inl han)
          · exact Or.inr (Or.inr hab)
        exact cspi_symBInnerCoherent_congr_eval (fun hev => hev_ghost_tr hev)
          e.inner e.valSym e.origTy (hcoh₁.symBInnerCoherent σ_b e hcB₁ hgB)
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨h_r, hr_r⟩ hpin => by
        have hread₁ : ∃ h_r₁ : SymHole, h_r₁.read? Ω = some (.loanShr ℓ_root snap) := by
          cases h_r with
          | anonHole u₀ Cu => exact ⟨.anonHole u₀ Cu, hr_r⟩
          | localHole y Cy =>
            by_cases hyx : y = loc
            · subst hyx; dsimp only [Ω₂] at hr_r; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr_r
              cases s_new with | dead _ => simp at hr_r | live vn =>
                exact False.elim (cssi_no_loanShr_in_plain (cssi_isPlainOrBot_props hnew_pl.1).1 hr_r)
            · simp only [Ω₂, SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hr_r
              exact ⟨.localHole y Cy, by simp [SymHole.read?, hr_r]⟩
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh₁.pinCoherent ℓ_root snap H a_hi w u hread₁ hpin
        exact ⟨τ_s, hres, a_l1, hrel, hev_tr hev⟩
      sglobCoherent := hcoh₁.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hbr heqEr hcar => by
        have hbr₁ : (∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ ty_b vy) ∨
            (∃ u vu, Ω.getAnon? u = some vu ∧ symValContainsBorrowShrTy ℓ ty_b vu) ∨
            (∃ A ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
              (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
          rcases hbr with ⟨y, vy, hy, hvy⟩ | han | hab
          · by_cases hyx : y = loc
            · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
              cases s_new with | dead _ => cases hy | live vn =>
                injection hy with h; injection h with h; subst h
                exact False.elim (cssi_no_borrowShrTy_in_noBor (cssi_isPlainOrBot_props hnew_pl.1).2.1 hvy)
            · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
          · exact Or.inr (Or.inl han)
          · exact Or.inr (Or.inr hab)
        rcases hcoh₁.shrLoanSnapEval ℓ ty_b τ hbr₁ heqEr hcar with
          ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ | hsg | hdyn
        · obtain ⟨t', hf', ht', hr'⟩ := hfind_tr hf ht hr
          exact Or.inl ⟨t', snap, hf', ht', hr', a_snap, hev_tr hev⟩
        · exact Or.inr (Or.inl hsg)
        · exact Or.inr (Or.inr hdyn)
      resLoanSnapEval := fun ℓ ty_b τ hbr heqEr hcar => by
        have hbr₁ : (∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowResTy ℓ ty_b vy) ∨
            (∃ u vu, Ω.getAnon? u = some vu ∧ symValContainsBorrowResTy ℓ ty_b vu) := by
          rcases hbr with ⟨y, vy, hy, hvy⟩ | han
          · by_cases hyx : y = loc
            · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
              cases s_new with | dead _ => cases hy | live vn =>
                injection hy with h; injection h with h; subst h
                exact False.elim (cssi_no_borrowResTy_in_noBor (cssi_isPlainOrBot_props hnew_pl.1).2.1 hvy)
            · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
          · exact Or.inr han
        obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ := hcoh₁.resLoanSnapEval ℓ ty_b τ hbr₁ heqEr hcar
        obtain ⟨t', hf', ht', hr'⟩ := hfind_tr hf ht hr
        exact ⟨t', snap, hf', ht', hr', a_snap, hev_tr hev⟩ }
  have hleaf₂ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ wit.Γ wit.Γ_symB wit.vals_symB env_exec :=
    ⟨fun s hs τ₀ => hleaf₁.1 s (by
        rw [mem_allSyms_iff_containsSym] at hs ⊢
        rcases hs with ⟨y, vy, hy, hvy⟩ | han | hab
        · by_cases hyx : y = loc
          · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
            cases s_new with | dead _ => cases hy | live vn =>
              injection hy with h; injection h with h; subst h; rw [hnew_pl.2 s] at hvy; cases hvy
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr hab)) τ₀,
     hleaf₁.2.1,
     fun σ e hcb hg => hleaf₁.2.2 σ e (by
        rcases hcb with ⟨y, vy, hy, hvy⟩ | han | hab
        · by_cases hyx : y = loc
          · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
            cases s_new with | dead _ => cases hy | live vn =>
              injection hy with h; injection h with h; subst h
              rw [cssi_containsSymB_false_of_hasNoSymB (cssi_isPlainOrBot_props hnew_pl.1).2.2.2.1 σ] at hvy; cases hvy
          · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · exact Or.inr (Or.inl han)
        · exact Or.inr (Or.inr hab)) hg⟩
  have habs_eq₂ : Ω₂.abs = Ω.abs := rfl
  have hstat_eq₂ : Ω₂.staticLoans = Ω.staticLoans := rfl
  have han_eq₂ : Ω₂.anons = Ω.anons := rfl
  have hallLoans_sub : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω.allLoans := by
    intro ℓ hm; rw [mem_allLoans_iff_containsLoan] at hm ⊢
    rcases hm with ⟨y, vy, hy, hvy⟩ | han | hab | hst
    · by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
        cases s_new with | dead _ => cases hy | live vn =>
          injection hy with h; injection h with h; subst h
          rw [cssi_containsLoan_false_of_plain hnew_pl.1 ℓ] at hvy; cases hvy
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr (Or.inl hab))
    · exact Or.inr (Or.inr (Or.inr hst))
  obtain ⟨ledger₂, hLedTrans, hsn_eq, hled_entries⟩ := cspi_localLedger_transport (Γ₂ := wit.Γ) (Ω₂ := Ω₂)
    (F_loc₂ := F_loc') (F_anon₂ := wit.F_anon) wit.ledger
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel
        hosted := by
          obtain ⟨h₀, hr₀⟩ := e.hosted
          cases h₀ with
          | anonHole u₀ Cu => exact ⟨.anonHole u₀ Cu, hr₀⟩
          | localHole y Cy =>
            by_cases hyx : y = loc
            · subst y; simp only [SymHole.read?, hget] at hr₀
              cases s_old with
              | dead _ => simp at hr₀
              | live vo => exact False.elim (cssi_no_loanShr_in_plain (cssi_isPlainOrBot_props hold_pl).1 hr₀)
            · exact ⟨.localHole y Cy, by simpa [Ω₂, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hr₀⟩
        hL := e.hL, hS := e.hS
        hsum := by rw [hphys_eq _ _ e.ℓ_phys]; exact e.hsum
        hshadow := hshadow_tr e.ℓ_root e.ℓ_phys e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := e.ownSnapToFrac })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hhost_shr_iff ℓ).mp h)
  obtain ⟨absLedger₂, hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω₂)
    (F_loc₂ := F_loc') (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
    (fun e _ => by unfold stateShrFracSumSym; rw [hphys_eq _ id e.ℓ_root])
  have hqret₂ : ∀ e ∈ ledger₂.entries, e.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'
    exact hqret₁ e he
  have hls₂ : wit.localShrSide.Covers ledger₂ (some wit.callShrBag.addrPins) :=
    hls₁.transport_ledger fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'
      exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have has₂ : wit.absShrSide.Covers (absLedger₂.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) := by
    refine ⟨fun p hp => ?_, has₁.2⟩
    simp only [List.mem_map] at hp
    rcases hp with ⟨e', he', rfl⟩
    obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
    rw [h1, h2, h3, h4]
    exact has₁.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
  have hwandWf₂ : ∀ ws, CallShrWandsBag.WandListWf Ω ws wit.callShrBag.relays →
      CallShrWandsBag.WandListWf Ω₂ ws wit.callShrBag.relays := by
    intro ws; induction ws with
    | nil => exact id
    | cons w ws' ih =>
      unfold CallShrWandsBag.WandListWf; rw [habs_eq₂]
      exact fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, ih h9⟩
  have hfaf₂ : CallShrWandsBag.fAbsFreeCoherent Ω₂ wit.F_abs wit.F_abs_free wit.callShrBag :=
    ⟨by rw [habs_eq₂]; exact hfaf₁.1,
     ⟨hfaf₁.2.1.1, fun r hr =>
       ⟨fun hc => (hfaf₁.2.1.2 r hr).1
          ((mem_allLoans_iff_containsLoan _ _).mp (hallLoans_sub _ ((mem_allLoans_iff_containsLoan _ _).mpr hc))),
        (hfaf₁.2.1.2 r hr).2⟩⟩,
     by rw [habs_eq₂]; exact hfaf₁.2.2.1,
     hwandWf₂ _ hfaf₁.2.2.2⟩
  have hextP₂ : extPinHook Ω₂ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab.of_abs_staticLoans_eq habs_eq₂ hstat_eq₂ hextP₁
  have hpin₂ : AllShrRefLoansPinned Ω₂ wit.Γ_symB wit.S wit.L (ledger₂.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun y vy hy ℓ hlr => ?_, hpin₁.2.1, habs_eq₂ ▸ hpin₁.2.2.1, fun σ e hc hg => ?_, hsn_eq ▸ hpin₁.2.2.2.2⟩
    · by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
        cases s_new with | dead _ => cases hy | live vn =>
          injection hy with h; injection h with h; subst h
          have hp := cssi_isPlainOrBot_props hnew_pl.1
          have h0 := (cspi_plug_noLB_shr_invariance (ownsSnap := wit.S.ownsSnapFn) (L := wit.L)
            (Γ_symB := wit.Γ_symB) .hole BorShrFracMap.empty (v_old := .bot (.scalar .Bool)) (v_new := vn)
            rfl (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows])
            (by simp [SymVal.hasNoSymB]) hp.2.2.1 hp.2.2.2.1).2.1 ℓ
          dsimp only [SymValCtx.plug] at h0
          rcases hlr with h1 | h2
          · rw [h0.1] at h1; simp [SymVal.containsLoanShr] at h1
          · rw [h0.2.1] at h2; simp [SymVal.containsBorrowShrRes] at h2
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hpin₁.1 y vy hy ℓ hlr
    · refine hpin₁.2.2.2.1 σ e (hc.imp_left fun hs => ?_) hg
      rcases hs with ⟨y, vy, hy, hvy⟩ | han | hab
      · by_cases hyx : y = loc
        · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
          cases s_new with | dead _ => cases hy | live vn =>
            injection hy with h; injection h with h; subst h
            rw [cssi_containsSymB_false_of_hasNoSymB (cssi_isPlainOrBot_props hnew_pl.1).2.2.2.1 σ] at hvy; cases hvy
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
      · exact Or.inr (Or.inl han)
      · exact Or.inr (Or.inr hab)
  have hwire₂ : CharonWireCoherent Ω₂ env_exec.innerOrigin wit.ectx :=
    hwire₁.perm (habs_eq₂ ▸ List.Perm.rfl)
  have hloanMutAt_iff : ∀ ℓ ty_m, hasLoanMutAt Ω₂ ℓ ty_m ↔ hasLoanMutAt Ω ℓ ty_m := by
    intro ℓ ty_m; constructor <;> rintro (⟨y, vy, hy, hvy⟩ | han | hab)
    · by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
        cases s_new with | dead _ => cases hy | live vn =>
          injection hy with h; injection h with h; subst h
          exact False.elim (cssi_no_loanMut_in_plain (cssi_isPlainOrBot_props hnew_pl.1).1 hvy)
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
    · by_cases hyx : y = loc
      · subst hyx; rw [hget] at hy
        cases s_old with | dead _ => cases hy | live vo =>
          injection hy with h; injection h with h; subst h
          exact False.elim (cssi_no_loanMut_in_plain (cssi_isPlainOrBot_props hold_pl).1 hvy)
      · exact Or.inl ⟨y, vy, by simpa [Ω₂, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
  have huns₂ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₂ :=
    ⟨fun ℓ e₁ e₂ len ⟨hm, ℓa, ea, la, hmL, hL⟩ =>
      huns₁.1 ℓ e₁ e₂ len ⟨hallLoans_sub ℓ hm, ℓa, ea, la, (hloanMutAt_iff ℓa _).mp hmL, hL⟩,
     fun ℓa ea la hmL hU A hA =>
      huns₁.2.1 ℓa ea la ((hloanMutAt_iff ℓa _).mp hmL) hU A (by rw [habs_eq₂] at hA; exact hA),
     fun ℓ ea la n hmL => huns₁.2.2.1 ℓ ea la n ((hloanMutAt_iff ℓ _).mp hmL),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 =>
      huns₁.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ ((hloanMutAt_iff ℓ₁ _).mp h1) ((hloanMutAt_iff ℓ₂ _).mp h2)⟩
  have hdag_tr : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₂ env_exec := by
    unfold InterpAbsDag
    iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hmut_d' : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₂ := fun A₁ hA₁ e₁ he₁ ℓ v he hv => by
      obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d A₁ hA₁ e₁ he₁ ℓ v he hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ((hloanMutAt_iff ℓ ty).mp hty)⟩
      unfold loanMutEraseTyCompat at hcomp ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, hcomp.1.2⟩, hcomp.2⟩
      have hy' := (Ω₂.getLocal?_eq_some_iff_mem_toList y sy).mpr hy
      by_cases hyx : y = loc
      · subst hyx; dsimp only [Ω₂] at hy'; rw [SymState.getLocal?_setLocal_self] at hy'
        injection hy' with hs; subst hs
        cases s_new with
        | dead _ => rfl
        | live vn => exact cspi_valLoanMutCompat_noLoans (cssi_isPlainOrBot_props hnew_pl.1).1
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy'
        exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy')
    have hcoh_d' : ProjSlotTyCoherent Ω₂ := fun σ r τ₁ τ₂ h1 h2 => by
      have hsub_p : ∀ τ, SymStateProjTyAt Ω₂ σ r τ → SymStateProjTyAt Ω σ r τ := fun τ hp => by
        rcases hp with hab | ⟨hb, hreg⟩
        · exact Or.inl hab
        · refine Or.inr ⟨?_, hreg⟩
          rcases hb with ⟨y, vy, hy, hvy⟩ | han | hab
          · by_cases hyx : y = loc
            · subst hyx; dsimp only [Ω₂] at hy; rw [SymState.getLocal?_setLocal_self] at hy
              cases s_new with
              | dead _ => cases hy
              | live vn =>
                injection hy with h; injection h with h; subst h
                exact False.elim (cssi_no_symBTy_of_hasNoSymB (cssi_isPlainOrBot_props hnew_pl.1).2.2.2.1 hvy)
            · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
              exact Or.inl ⟨y, vy, hy, hvy⟩
          · exact Or.inr (Or.inl han)
          · exact Or.inr (Or.inr hab)
      exact hcoh_d σ r τ₁ τ₂ (hsub_p τ₁ h1) (hsub_p τ₂ h2)
    isplitr
    · ipureintro
      exact ⟨by unfold EdgeResCtxWF SymState.AbsIdFresh SymState.containsAbsId at hwc_d ⊢; simpa only [habs_eq₂] using hwc_d,
        by unfold HandoffEdgesWF at hwe_d ⊢; simpa only [habs_eq₂] using hwe_d,
        hEnv_d, hcoh_d', hmut_d', hsr_d.mono_active hallLoans_sub,
        fun aid ha => hfr_d aid (by unfold SymState.AbsIdFresh SymState.containsAbsId at ha ⊢; simpa only [← habs_eq₂] using ha),
        fun ℓ hm => hio_d ℓ (hallLoans_sub ℓ hm),
        by simpa only [habs_eq₂] using hwu_d,
        by simpa only [habs_eq₂] using hru_d⟩
    · rw [habs_eq₂]; iexact HdagL
  iintro #Hsglob Hloc Han Hpoly HanMut #Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp #Hlb Hret
  have hgetStat_eq₂ : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := fun _ => rfl
  obtain ⟨dynStatRes₂, hDynTrans⟩ := wit.dynStatRes.transport_congr
    (vals₂ := env_exec.vals) (Ω₂ := Ω₂) (hstatUniq := wit.dynStatRes.statUniq)
    (fun ℓ _ h _ => by rw [← hgetStat_eq₂ ℓ]; exact h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  let statRes₂ : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω₂.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries
      nodupLoans := wit.statRes.nodupLoans
      staticL := wit.statRes.staticL
      inView := fun x hx => by
        have h0 := wit.statRes.inView x hx
        rw [crateStaticView_getStaticLoan?_eq_some_iff] at h0 ⊢
        exact ⟨(hgetStat_eq₂ x.1.1).trans h0.1, h0.2⟩
      covers := fun ℓ ty h => wit.statRes.covers ℓ ty (by
        rw [crateStaticView_getStaticLoan?_eq_some_iff] at h ⊢
        exact ⟨(hgetStat_eq₂ ℓ).symm.trans h.1, h.2⟩) }
  let wit₂ : CharonStateWit sc γt Ω₂ env_exec :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?
      F_loc := F_loc', F_anon := wit.F_anon, F_abs := wit.F_abs
      complSyms := wit.complSyms, llbcLoc := llbcLoc', llbcAnon := wit.llbcAnon
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := ledger₂
      callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLedger₂, statRes := statRes₂
      dynStatRes := dynStatRes₂, extShrRetired := wit.extShrRetired
      localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iapply (CharonStateInterp_intro wit₂)
  unfold CharonStateInterpBody
  dsimp only [wit₂]
  isplitr; · ipureintro; exact hwf₂
  isplitr; · ipureintro; exact hcoh₂
  isplitr; · ipureintro; exact hinj₂
  isplitr; · ipureintro; exact ⟨hwire₂, hpin₂, huns₂, hleaf₂, hqret₂, hls₂, has₂, hsbf₁, hfaf₂, hextP₂⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · unfold OwnAnonSlots; rw [han_eq₂]; iexact Han
  isplitl [Hpoly]; · unfold OwnAnonPolyVals; rw [han_eq₂]; iexact Hpoly
  isplitl [HanMut]
  · iapply (cspi_anonMutPayloads_congr_eval
      (anonTy₁? := wit.anonTy?) (anonTy₂? := wit.anonTy?)
      (anonApp₁? := wit.anonApp?) (anonApp₂? := wit.anonApp?)
      (llbcAnon₁ := wit.llbcAnon) (llbcAnon₂ := wit.llbcAnon)
      han_eq₂ (rfl : env_exec.innerOrigin = env_exec.innerOrigin)
      (fun u _ _ => by
        cases wit.anonApp? u with
        | some t_u => exact Or.inl ⟨t_u, rfl⟩
        | none => exact Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      (fun _ hev => hev_tr hev) (fun _ _ _ => rfl))
    iexact HanMut
  isplitr; · iexact Hbdp
  isplitl [Hdag]; · iapply hdag_tr; iexact Hdag
  isplitl [Hshr]; · unfold InterpAbsShrDagEager SymState.AbsIdFresh SymState.containsAbsId; simp only [habs_eq₂]; iexact Hshr
  isplitl [Hbag]; · iexact Hbag
  isplitl [Hled]; · iapply hLedTrans; iexact Hled
  isplitl [Habs]; · iapply hAbsTrans; iexact Habs
  isplitl [Hstat]; · dsimp only [statRes₂, StaticShrLoanReserve.inv]; iexact Hstat
  isplitl [Hdyn]; · iapply hDynTrans; iexact Hdyn
  iframe Hcomp Hlb Hret

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Phase-2 `StorageLive` repack specialization of `cssi_reassemble_stateInterp_localSlot_plain`. -/
theorem cssc_storageLive_repack
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr' : StackFrame (BasicMem T))
    {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {loc : LocalId} {s_old : LocalSlot} {τ_d : SymTy}
    {F_loc' : LocalId → BorShrFracMap} {llbcLoc' : LocalId → LLBCVal}
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext (Ω.storageLive loc τ_d))
    (hget : Ω.getLocal? loc = some s_old)
    (hold_pl : match s_old with | .dead _ => True | .live v => v.isPlainOrBot = true)
    (hF_ne : ∀ y, y ≠ loc → F_loc' y = wit.F_loc y)
    (hcoh₁ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (hleaf₁ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hls₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (has₁ : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsbf₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfaf₁ : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextP₁ : extPinHook Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' (Ω.storageLive loc τ_d) -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' wit.llbcAnon (Ω.storageLive loc τ_d) -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr' (Ω.storageLive loc τ_d) env_exec extPinHook :=
  cssi_reassemble_stateInterp_localSlot_plain γt γf fr' env_exec wit hstab hwf₁ hwf₂ hget hold_pl
    ⟨by rw [SymVal.isPlainOrBot.eq_def], fun _ => by simp [SymVal.containsSym]⟩ hF_ne hcoh₁ hinj₁ hwire₁ hpin₁ huns₁ hleaf₁
    hqret₁ hls₁ has₁ hsbf₁ hfaf₁ hextP₁

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Phase-2 Mode-A `StorageDead` repack specialization of `cssi_reassemble_stateInterp_localSlot_plain`. -/
theorem cssc_storageDead_clean_repack
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr' : StackFrame (BasicMem T))
    {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {loc : LocalId} {s_old : LocalSlot} {τ : SymTy}
    {F_loc' : LocalId → BorShrFracMap} {llbcLoc' : LocalId → LLBCVal}
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext (Ω.setLocal loc (.dead τ)))
    (hget : Ω.getLocal? loc = some s_old)
    (hold_pl : match s_old with | .dead _ => True | .live v => v.isPlainOrBot = true)
    (hF_ne : ∀ y, y ≠ loc → F_loc' y = wit.F_loc y)
    (hcoh₁ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (hleaf₁ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hls₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (has₁ : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsbf₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfaf₁ : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextP₁ : extPinHook Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' (Ω.setLocal loc (.dead τ)) -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' wit.llbcAnon (Ω.setLocal loc (.dead τ)) -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr' (Ω.setLocal loc (.dead τ)) env_exec extPinHook :=
  cssi_reassemble_stateInterp_localSlot_plain γt γf fr' env_exec wit hstab hwf₁ hwf₂ hget hold_pl
    trivial hF_ne hcoh₁ hinj₁ hwire₁ hpin₁ huns₁ hleaf₁
    hqret₁ hls₁ has₁ hsbf₁ hfaf₁ hextP₁

private def cssi_relocHole_to_anon (loc : LocalId) (u : LLBC.Unnamed) : SymHole → SymHole
  | .localHole y Cy => if y = loc then .anonHole u Cy else .localHole y Cy
  | .anonHole w Cw => .anonHole w Cw

private def cssi_relocTarget_to_anon (loc : LocalId) (u : LLBC.Unnamed) : SymReadTarget → SymReadTarget
  | .symHole h => .symHole (cssi_relocHole_to_anon loc u h)
  | other => other

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
mutual
  private theorem cssi_nestedInnerAddrPinsStep_to_empty
      (L io : LLBC.Loan → LLBC.Loan) (placePin : BackSlotKey → List MrPlace)
      (ℓ_outer : LLBC.Loan) (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat) :
      (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).2 =
        (NestedInnerAddrPinsStep (GF := GF) krate L io (fun _ => []) ℓ_outer nextIdx v τ).2 ∧
      ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).1 ⊢@{IProp GF}
        (NestedInnerAddrPinsStep (GF := GF) krate L io (fun _ => []) ℓ_outer nextIdx v τ).1) := by
    rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    cases τ with
    | pattern τ_in _ =>
      exact cssi_nestedInnerAddrPinsStep_to_empty L io placePin ℓ_outer v τ_in nextIdx
    | box τ_in =>
      cases v with
      | box w => exact cssi_nestedInnerAddrPinsStep_to_empty L io placePin ℓ_outer w τ_in nextIdx
      | _ => exact ⟨rfl, .rfl⟩
    | ref r τ_in rk =>
      cases rk with
      | Shared => exact ⟨rfl, .rfl⟩
      | Mut =>
        cases v with
        | borrowMut ℓ_in w_in =>
          dsimp only
          have hhere :
              (match (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
               | some p_in => iprop((L ℓ_in) ↦addr p_in)
               | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in)) ⊢@{IProp GF}
              (∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in) := by
            cases (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
            | some p_in => iintro H; iexists p_in; iexact H
            | none => exact .rfl
          by_cases hb : τ_in.hasBorrows = true
          · simp only [hb, ↓reduceIte]
            have ⟨heq, hsub⟩ := cssi_nestedInnerAddrPinsStep_to_empty L io placePin ℓ_outer w_in τ_in
              (fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ)
            exact ⟨heq, BI.sep_mono hhere hsub⟩
          · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, hhere⟩
        | _ => exact ⟨rfl, .rfl⟩
    | tuple τs =>
      cases v with
      | tuple vs => exact cssi_nestedInnerAddrPinsList_to_empty L io placePin ℓ_outer nextIdx vs τs
      | _ => exact ⟨rfl, .rfl⟩
    | adt id rs ts cs trs =>
      cases v with
      | tuple vs =>
        dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact ⟨rfl, .rfl⟩
        | some fTys => exact cssi_nestedInnerAddrPinsList_to_empty L io placePin ℓ_outer nextIdx vs fTys
      | variant tyId vid disc vs =>
        dsimp only
        by_cases h : (tyId == id) = true
        · simp only [h, ↓reduceIte]
          cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => exact ⟨rfl, .rfl⟩
          | some vTys => exact cssi_nestedInnerAddrPinsList_to_empty L io placePin ℓ_outer nextIdx vs vTys
        · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, .rfl⟩
      | _ => exact ⟨rfl, .rfl⟩
    | array elemTy _ | slice elemTy =>
      cases v with
      | array _ es | slice _ es =>
        exact cssi_nestedInnerAddrPinsList_to_empty L io placePin ℓ_outer nextIdx es (es.map fun _ => elemTy)
      | _ => exact ⟨rfl, .rfl⟩
    | _ => exact ⟨rfl, .rfl⟩
  termination_by (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  private theorem cssi_nestedInnerAddrPinsList_to_empty
      (L io : LLBC.Loan → LLBC.Loan) (placePin : BackSlotKey → List MrPlace)
      (ℓ_outer : LLBC.Loan) :
      ∀ (nextIdx : RegionVar → Nat) (vs : List SymVal) (τs : List SymTy),
        (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx vs τs).2 =
          (NestedInnerAddrPinsList (GF := GF) krate L io (fun _ => []) ℓ_outer nextIdx vs τs).2 ∧
        ((NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx vs τs).1 ⊢@{IProp GF}
          (NestedInnerAddrPinsList (GF := GF) krate L io (fun _ => []) ℓ_outer nextIdx vs τs).1)
    | nextIdx, v :: vs, τ :: τs => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
      have ⟨heq₁, hhd⟩ := cssi_nestedInnerAddrPinsStep_to_empty L io placePin ℓ_outer v τ nextIdx
      rw [heq₁]
      have ⟨heq₂, htl⟩ := cssi_nestedInnerAddrPinsList_to_empty L io placePin ℓ_outer
        (NestedInnerAddrPinsStep (GF := GF) krate L io (fun _ => []) ℓ_outer nextIdx v τ).2 vs τs
      exact ⟨heq₂, BI.sep_mono hhd htl⟩
    | _, [], _ | _, _ :: _, [] => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; exact ⟨rfl, .rfl⟩
  termination_by _ vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Full 20-conjunct Phase-2 `CharonStateInterp` re-assembly for **`StorageDead` `!isPlainOrBot`
    `allocAnon` + `killLocal`** (`[P1-2]`): moves `(loc, .live v_loc)` cleanly into fresh anonymous
    slot `(u, v_loc)` in `Ω₁ = (Ω.setAnon u v_loc).setLocal loc (.dead τ)`, supporting both
    Mode-B (`optApp = some t_u` → `OwnAnonPolyVals`) and Mode-A (`optApp = none` → `AnonMutPayloads`). -/
theorem cssi_reassemble_stateInterp_storageDead_allocAnon
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr' : StackFrame (BasicMem T))
    {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {loc : LocalId} {τ_loc τ : SymTy} {optApp : Option TyApp} {v_loc : SymVal} {u : LLBC.Unnamed}
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (_hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext ((Ω.setAnon u v_loc).setLocal loc (.dead τ)))
    (hget : Ω.getLocal? loc = some (.live v_loc))
    (hnone : Ω.getAnon? u = none)
    (_hty_loc : sc.localTy? loc = some τ_loc)
    (hcoh₁ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (hleaf₁ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hls₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (has₁ : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsbf₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfaf₁ : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextP₁ : extPinHook Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let Ω₁ := (Ω.setAnon u v_loc).setLocal loc (.dead τ)
    let anonTy?' := fun w => if w = u then some τ_loc else wit.anonTy? w
    let F_loc' := fun y => if y = loc then BorShrFracMap.empty else wit.F_loc y
    let F_anon' := fun w => if w = u then wit.F_loc loc else wit.F_anon w
    let llbcLoc' := fun y => if y = loc then .bot else wit.llbcLoc y
    let llbcAnon' := fun w => if w = u then wit.llbcLoc loc else wit.llbcAnon w
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω₁ -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt anonTy?' F_anon' llbcAnon' Ω₁ -∗
    (match optApp with
     | some t_u =>
       iprop(⌜SymTyAppCompat sc.env τ_loc t_u⌝ ∗
         ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u (wit.llbcLoc loc))
     | none =>
       AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
         sc.opaqueAdts sc.sglobSig Ω env_exec (fun _ => []) v_loc τ_loc (wit.llbcLoc loc)) -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' llbcAnon' Ω₁ -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr' Ω₁ env_exec extPinHook := by
  intro Ω₁ anonTy?' F_loc' F_anon' llbcLoc' llbcAnon'
  let anonApp?' := fun w => if w = u then optApp else wit.anonApp? w
  have hreloc_read : ∀ (h : SymHole) (w : SymVal),
      h.read? Ω = some w → (cssi_relocHole_to_anon loc u h).read? Ω₁ = some w := by
    intro h w hr
    cases h with
    | localHole y Cy =>
      by_cases hyx : y = loc
      · subst hyx; simp only [cssi_relocHole_to_anon, ↓reduceIte, SymHole.read?]
        change (match (Ω.setAnon u v_loc).getAnon? u with | some v => Cy.extract? v | none => none) = _
        rw [SymState.getAnon?_setAnon_self]
        simpa [SymHole.read?, hget] using hr
      · simp only [cssi_relocHole_to_anon, hyx, ↓reduceIte, SymHole.read?]
        simpa [Ω₁, SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr
    | anonHole w₀ Cw =>
      have hne : w₀ ≠ u := fun he => by
        subst w₀; simp only [SymHole.read?, hnone] at hr; cases hr
      simp only [cssi_relocHole_to_anon, SymHole.read?]
      change (match (Ω.setAnon u v_loc).getAnon? w₀ with | some v => Cw.extract? v | none => none) = _
      rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne)]
      exact hr
  have hreloc_back : ∀ (h₁ : SymHole) (w : SymVal),
      h₁.read? Ω₁ = some w → ∃ h₀ : SymHole, h₀.read? Ω = some w := by
    intro h₁ w hr
    cases h₁ with
    | localHole y Cy =>
      by_cases hyx : y = loc
      · subst hyx; simp only [Ω₁, SymHole.read?, SymState.getLocal?_setLocal_self] at hr; cases hr
      · simp only [Ω₁, SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hr
        exact ⟨.localHole y Cy, hr⟩
    | anonHole w₀ Cw =>
      by_cases huu : w₀ = u
      · subst w₀; simp only [Ω₁, SymHole.read?] at hr
        change (match (Ω.setAnon u v_loc).getAnon? u with | some v => Cw.extract? v | none => none) = _ at hr
        rw [SymState.getAnon?_setAnon_self] at hr
        exact ⟨.localHole loc Cw, by simpa [SymHole.read?, hget] using hr⟩
      · simp only [Ω₁, SymHole.read?] at hr
        change (match (Ω.setAnon u v_loc).getAnon? w₀ with | some v => Cw.extract? v | none => none) = _ at hr
        rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hr
        exact ⟨.anonHole w₀ Cw, hr⟩
  have hhost_shr_iff : ∀ ℓ, SymHoleHostedLoanShr Ω₁ ℓ ↔ SymHoleHostedLoanShr Ω ℓ := by
    intro ℓ; constructor
    · rintro ⟨h₁, sn, hr⟩; obtain ⟨h₀, hr₀⟩ := hreloc_back h₁ (.loanShr ℓ sn) hr; exact ⟨h₀, sn, hr₀⟩
    · rintro ⟨h₀, sn, hr⟩; exact ⟨cssi_relocHole_to_anon loc u h₀, sn, hreloc_read h₀ (.loanShr ℓ sn) hr⟩
  have hhost_mut_iff : ∀ ℓ, SymHoleHostedLoanMut Ω₁ ℓ ↔ SymHoleHostedLoanMut Ω ℓ := by
    intro ℓ; constructor
    · rintro ⟨h₁, ty_m, hr⟩; obtain ⟨h₀, hr₀⟩ := hreloc_back h₁ (.loanMut ℓ ty_m) hr; exact ⟨h₀, ty_m, hr₀⟩
    · rintro ⟨h₀, ty_m, hr⟩; exact ⟨cssi_relocHole_to_anon loc u h₀, ty_m, hreloc_read h₀ (.loanMut ℓ ty_m) hr⟩
  have hmem_loc_iff : ∀ {P : SymVal → Prop},
      ((∃ y vy, Ω₁.getLocal? y = some (.live vy) ∧ P vy) ∨
       (∃ w vw, Ω₁.getAnon? w = some vw ∧ P vw)) ↔
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨
       (∃ w vw, Ω.getAnon? w = some vw ∧ P vw)) := by
    intro P; constructor
    · rintro (⟨y, vy, hy, hpy⟩ | ⟨w, vw, hw, hpw⟩)
      · by_cases hyx : y = loc
        · subst hyx; simp only [Ω₁, SymState.getLocal?_setLocal_self] at hy; cases hy
        · simp only [Ω₁, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
          exact Or.inl ⟨y, vy, hy, hpy⟩
      · by_cases huu : w = u
        · subst w; change (Ω.setAnon u v_loc).getAnon? u = some vw at hw
          rw [SymState.getAnon?_setAnon_self] at hw; cases hw
          exact Or.inl ⟨loc, v_loc, hget, hpw⟩
        · change (Ω.setAnon u v_loc).getAnon? w = some vw at hw
          rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hw
          exact Or.inr ⟨w, vw, hw, hpw⟩
    · rintro (⟨y, vy, hy, hpy⟩ | ⟨w, vw, hw, hpw⟩)
      · by_cases hyx : y = loc
        · subst y; rw [hget] at hy; cases hy
          exact Or.inr ⟨u, v_loc, by change (Ω.setAnon u v_loc).getAnon? u = _; rw [SymState.getAnon?_setAnon_self], hpy⟩
        · exact Or.inl ⟨y, vy, by simpa [Ω₁, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy, hpy⟩
      · have hne : w ≠ u := fun he => by subst w; rw [hnone] at hw; cases hw
        exact Or.inr ⟨w, vw, by
          change (Ω.setAnon u v_loc).getAnon? w = _; rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne)]; exact hw, hpw⟩
  have hmem_three_iff : ∀ {P : SymVal → Prop} {Q : Prop},
      ((∃ y vy, Ω₁.getLocal? y = some (.live vy) ∧ P vy) ∨
       (∃ w vw, Ω₁.getAnon? w = some vw ∧ P vw) ∨ Q) ↔
      ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨
       (∃ w vw, Ω.getAnon? w = some vw ∧ P vw) ∨ Q) := fun {P Q} =>
    ⟨fun h => by
      rcases h with hloc | han | hq
      · exact ((hmem_loc_iff (P := P)).mp (Or.inl hloc)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact ((hmem_loc_iff (P := P)).mp (Or.inr han)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr hq),
     fun h => by
      rcases h with hloc | han | hq
      · exact ((hmem_loc_iff (P := P)).mpr (Or.inl hloc)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact ((hmem_loc_iff (P := P)).mpr (Or.inr han)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr hq)⟩
  have hextMut_iff : ∀ ℓ,
      ExtMutInState sc.ext Ω₁ ℓ ↔ ExtMutInState sc.ext Ω ℓ := fun ℓ => by
    unfold ExtMutInState
    exact and_congr_right fun _ => hmem_three_iff
  have hinj₂ : ExtRootLoanMapInj sc.ext Ω₁ sc.sglob wit.L :=
    hinj₁.mono (fun _ _ _ h => h)
      (fun ℓ₀ hp => by
        rcases hp with hs | hst | hm | he
        · exact Or.inl ((hhost_shr_iff ℓ₀).mp hs)
        · exact Or.inr (Or.inl hst)
        · exact Or.inr (Or.inr (Or.inl ((hhost_mut_iff ℓ₀).mp hm)))
        · exact Or.inr (Or.inr (Or.inr ((hextMut_iff ℓ₀).mp he))))
      (fun ℓ₀ hns₀ => by
        rcases hns₀ with h1 | h2 | h3
        · exact Or.inl ((hhost_shr_iff ℓ₀).mp h1)
        · exact Or.inr (Or.inl ((hhost_mut_iff ℓ₀).mp h2))
        · exact Or.inr (Or.inr ((hextMut_iff ℓ₀).mp h3)))
      (fun ℓ₀ hs => (hhost_shr_iff ℓ₀).mp hs)
      (fun _ h => h)
  have hphys_eq : ∀ (owns : LLBC.Loan → Bool) (Lm : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
      stateShrFracSumPhys owns sc.env.krate Ω₁ wit.Γ_symB Lm F_loc' F_anon' wit.F_abs ℓ₀ wit.complSyms =
      stateShrFracSumPhys owns sc.env.krate Ω wit.Γ_symB Lm wit.F_loc wit.F_anon wit.F_abs ℓ₀ wit.complSyms := by
    intro owns Lm ℓ₀
    unfold stateShrFracSumPhys; congr 1; congr 1
    have hp_loc1 := cspi_extTreeMap_insert_some_perm Ω.locals (.dead τ) hget
    have hp_loc2 := cspi_extTreeMap_erase_cons_perm Ω.locals hget
    have hp_an1 := cspi_extTreeMap_insert_none_perm Ω.anons v_loc hnone
    dsimp only [Ω₁, SymState.setLocal, SymState.setAnon]
    rw [os_rat_perm_sum_eq (hp_loc1.map _), os_rat_perm_sum_eq (hp_loc2.map _), os_rat_perm_sum_eq (hp_an1.map _)]
    simp only [List.map_cons, List.sum_cons]
    dsimp only [F_anon']
    simp only [↓reduceIte]
    have hring : ∀ (x₁ x₂ y z₁ z₂ : Rat), x₁ = x₂ → z₁ = z₂ → (0 + x₁) + (y + z₁) = (y + x₂) + z₂ :=
      fun x₁ x₂ y z₁ z₂ hx hz => by subst hx hz; rw [Rat.zero_add, ← Rat.add_assoc, Rat.add_comm x₁ y]
    refine hring _ _ _ _ _
      (os_rat_sum_eq _ _ _ fun ⟨y, s⟩ hm => ?_)
      (os_rat_sum_eq _ _ _ fun ⟨w, vw⟩ hm => ?_)
    · have hne : y ≠ loc := fun he => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [F_loc', hne]
    · have hne : w ≠ u := fun he => by
        subst w; have hwu := (Ω.getAnon?_eq_some_iff_mem_toList u vw).mpr hm; rw [hnone] at hwu; cases hwu
      simp [hne]
  have hres_eq : ∀ ℓ_v,
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω₁ id F_loc' F_anon' wit.F_abs ℓ_v =
      stateResOnlyFracSum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_v := by
    intro ℓ_v; unfold stateResOnlyFracSum; congr 1
    have hp_loc1 := cspi_extTreeMap_insert_some_perm Ω.locals (.dead τ) hget
    have hp_loc2 := cspi_extTreeMap_erase_cons_perm Ω.locals hget
    have hp_an1 := cspi_extTreeMap_insert_none_perm Ω.anons v_loc hnone
    dsimp only [Ω₁, SymState.setLocal, SymState.setAnon]
    rw [os_rat_perm_sum_eq (hp_loc1.map _), os_rat_perm_sum_eq (hp_loc2.map _), os_rat_perm_sum_eq (hp_an1.map _)]
    simp only [List.map_cons, List.sum_cons]
    dsimp only [F_anon']
    simp only [↓reduceIte]
    have hring : ∀ (x₁ x₂ y z₁ z₂ : Rat), x₁ = x₂ → z₁ = z₂ → (0 + x₁) + (y + z₁) = (y + x₂) + z₂ :=
      fun x₁ x₂ y z₁ z₂ hx hz => by subst hx hz; rw [Rat.zero_add, ← Rat.add_assoc, Rat.add_comm x₁ y]
    refine hring _ _ _ _ _
      (os_rat_sum_eq _ _ _ fun ⟨y, s⟩ hm => ?_)
      (os_rat_sum_eq _ _ _ fun ⟨w, vw⟩ hm => ?_)
    · have hne : y ≠ loc := fun he => by
        subst y; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
      simp [F_loc', hne]
    · have hne : w ≠ u := fun he => by
        subst w; have hwu := (Ω.getAnon?_eq_some_iff_mem_toList u vw).mpr hm; rw [hnone] at hwu; cases hwu
      simp [hne]
  have hcontainShr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω₁ ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := by
    intro ℓ_r; unfold SymStateContainsBorrowShr
    exact hmem_three_iff
  have hshadow_tr : ∀ ℓ_root ℓ_phys,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω₁ wit.Γ_symB wit.L F_loc' F_anon' wit.F_abs ℓ_root ℓ_phys wit.complSyms := by
    intro ℓ_root ℓ_phys ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
    refine ⟨⟨fun y vy hy => ?_, fun w vw hw => ?_,
        fun A hA => (hab A hA).imp_right (hcontainShr_iff ℓ_root).mpr,
        hcp.imp_right (hcontainShr_iff ℓ_root).mpr⟩,
      ⟨fun ℓ_v hne hL => by
         unfold stateShrFracSumSym; rw [hphys_eq _ id ℓ_v]
         exact (hs ℓ_v hne hL).imp_right (hcontainShr_iff ℓ_root).mpr,
       fun ℓ_v hne hL => by rw [hres_eq ℓ_v]; exact hr ℓ_v hne hL⟩⟩
    · by_cases hyx : y = loc
      · subst y; simp only [Ω₁, SymState.getLocal?_setLocal_self] at hy; cases hy
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
        exact (hl y vy hy).imp_right (hcontainShr_iff ℓ_root).mpr
    · by_cases huu : w = u
      · subst w; change (Ω.setAnon u v_loc).getAnon? u = some vw at hw
        rw [SymState.getAnon?_setAnon_self] at hw; cases hw
        exact (hl loc v_loc hget).imp_right (hcontainShr_iff ℓ_root).mpr
      · change (Ω.setAnon u v_loc).getAnon? w = some vw at hw
        rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hw
        exact (ha w vw hw).imp_right (hcontainShr_iff ℓ_root).mpr
  have hfind_tr : ∀ {ℓ t_loan snap},
      findLoanShr? Ω ℓ = some t_loan →
      t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω₁ ℓ = some t_loan' ∧
        t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω₁ = some (.loanShr ℓ snap) := by
    intro ℓ t_loan snap hf ht hr
    have hr₁ : (cssi_relocTarget_to_anon loc u t_loan).isHoleTarget = true ∧
        (cssi_relocTarget_to_anon loc u t_loan).read? Ω₁ = some (.loanShr ℓ snap) := by
      cases t_loan with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | absHole aid idx Ca => exact ⟨rfl, hr⟩
      | symHole h => exact ⟨rfl, hreloc_read h (.loanShr ℓ snap) hr⟩
    have hfindSome_none : ∀ {α β : Type} {xs : List α} {f : α → Option β},
        xs.findSome? f = none → ∀ a ∈ xs, f a = none := by
      intro α β xs f h; induction xs with
      | nil => intro _ ha; cases ha
      | cons z zs ih =>
        simp only [List.findSome?_cons] at h
        cases hfz : f z with
        | some _ => rw [hfz] at h; cases h
        | none =>
          rw [hfz] at h
          intro a ha; rcases List.mem_cons.mp ha with rfl | hm
          · exact hfz
          · exact ih h a hm
    have hfindSome_mem : ∀ {α β : Type} {xs : List α} {f : α → Option β} {b : β},
        xs.findSome? f = some b → ∃ a ∈ xs, f a = some b := by
      intro α β xs f b h; induction xs with
      | nil => simp at h
      | cons z zs ih =>
        simp only [List.findSome?_cons] at h
        cases hfz : f z with
        | some b' => rw [hfz] at h; injection h with hb; subst hb; exact ⟨z, .head _, hfz⟩
        | none => rw [hfz] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩
    have hf₁_hole : ∃ t', findLoanShr? Ω₁ ℓ = some t' ∧ t'.isHoleTarget = true := by
      unfold findLoanShr?
      split
      · rename_i t₀ hlf
        obtain ⟨⟨y, _⟩, _, hfy⟩ := hfindSome_mem hlf
        dsimp only at hfy
        cases hg : Ω₁.getLocal? y <;> simp [hg] at hfy; rename_i sy; cases sy <;> simp at hfy
        rcases hfy with ⟨_, _, rfl⟩; exact ⟨_, rfl, rfl⟩
      · rename_i hlf
        split
        · rename_i t₀ haf
          obtain ⟨⟨w, _⟩, _, hfu⟩ := hfindSome_mem haf
          dsimp only at hfu
          cases hg : Ω₁.getAnon? w <;> simp [hg] at hfu; rcases hfu with ⟨_, _, rfl⟩; exact ⟨_, rfl, rfl⟩
        · rename_i haf
          have hf_rest := hf
          unfold findLoanShr? at hf_rest
          split at hf_rest
          · exfalso
            rename_i t₀ h0
            obtain ⟨⟨y, _⟩, _, hfy⟩ := hfindSome_mem h0
            dsimp only at hfy
            cases hgy : Ω.getLocal? y <;> simp [hgy] at hfy; rename_i sy; cases sy <;> simp at hfy; rename_i vy
            rcases hfy with ⟨Cy, hCy, _⟩
            by_cases hyx : y = loc
            · subst y; rw [hget] at hgy; cases hgy
              have hgu₁ : Ω₁.getAnon? u = some v_loc := by
                change (Ω.setAnon u v_loc).getAnon? u = _; exact SymState.getAnon?_setAnon_self Ω u v_loc
              have hn := hfindSome_none haf (u, v_loc) ((Ω₁.getAnon?_eq_some_iff_mem_toList u v_loc).mp hgu₁)
              simp [hgu₁, hCy] at hn
            · have hgy₁ : Ω₁.getLocal? y = some (.live vy) := by
                simpa [Ω₁, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hgy
              have hn := hfindSome_none hlf (y, .live vy) ((Ω₁.getLocal?_eq_some_iff_mem_toList y (.live vy)).mp hgy₁)
              simp [hgy₁, hCy] at hn
          · split at hf_rest
            · exfalso
              rename_i t₀ h0
              obtain ⟨⟨w, _⟩, _, hfu⟩ := hfindSome_mem h0
              dsimp only at hfu
              cases hgw : Ω.getAnon? w <;> simp [hgw] at hfu; rename_i vw
              rcases hfu with ⟨Cw, hCw, _⟩
              have hne : w ≠ u := fun he => by subst w; rw [hnone] at hgw; cases hgw
              have hgw₁ : Ω₁.getAnon? w = some vw := by
                change (Ω.setAnon u v_loc).getAnon? w = _
                rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne)]; exact hgw
              have hn := hfindSome_none haf (w, vw) ((Ω₁.getAnon?_eq_some_iff_mem_toList w vw).mp hgw₁)
              simp [hgw₁, hCw] at hn
            · exact ⟨t_loan, hf_rest, ht⟩
    obtain ⟨t', hf', ht'⟩ := hf₁_hole
    rcases findLoanShr?_sound hf' with ⟨_, snap', hr'⟩ | ⟨_, _, hst_eq⟩
    · have hsn_eq : snap' = snap :=
        cspi_readTarget_loanShr_unique (sc := sc) hwf₂ ht' hr₁.1 hr' hr₁.2
      subst hsn_eq; exact ⟨t', hf', ht', hr'⟩
    · subst hst_eq; simp [SymReadTarget.isHoleTarget] at ht'
  have hev_tr : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals v τ a :=
    cspi_evalSymVal_congr_loanShr_pres (fun _ _ _ hf ht hr => hfind_tr hf ht hr)
      (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
  have hev_ghost_tr : ∀ {vals : SymValEnv sc.ctx} {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.withGhostStaticLoans wit.extShrLoans) vals v τ a :=
    cssi_evalSymVal_withGhost_of_hole_tr (sc := sc) (Ω₁ := Ω) (Ω₂ := Ω₁) wit.extShrLoans rfl hfind_tr
  have hcoh₂ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₁ wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
    { staticSigValid := hcoh₁.staticSigValid
      staticLoansWf := hcoh₁.staticLoansWf
      symCoherent := fun σ τ' hc =>
        hcoh₁.symCoherent σ τ' (hmem_three_iff.mp hc)
      symBCoherent := fun σ τ' hc => by
        have hc₁ : SymStateContainsEnvSymBTy Ω σ τ' := by
          rcases hc with hloc | han | hab
          · exact ((hmem_loc_iff (P := fun v => symValContainsSymBTy σ τ' v)).mp (Or.inl hloc)).elim
              Or.inl (fun h => Or.inr (Or.inl h))
          · exact ((hmem_loc_iff (P := fun v => symValContainsSymBTy σ τ' v)).mp (Or.inr han)).elim
              Or.inl (fun h => Or.inr (Or.inl h))
          · exact Or.inr (Or.inr hab)
        rcases hcoh₁.symBCoherent σ τ' hc₁ with
          ⟨e, a_l1, heq, hgetS, heq_orig, hvis, hev⟩ |
          ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, heq_orig, hgetS, hsl, harr, hlen, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hgetS, heq_orig, hvis, hev_ghost_tr hev⟩
        · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, hτ, heq_orig, hgetS, hsl, harr, hlen, hcast, hev_ghost_tr hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcB hgetS hcs => by
        refine hcoh₁.symBPlainSymCoherent σ_b e σ τ₀ ?_ hgetS hcs
        rcases hcB with hloc | han | hab
        · exact ((hmem_loc_iff (P := fun v => v.containsSymB σ_b = true)).mp (Or.inl hloc)).elim
            Or.inl (fun h => Or.inr (Or.inl h))
        · exact ((hmem_loc_iff (P := fun v => v.containsSymB σ_b = true)).mp (Or.inr han)).elim
            Or.inl (fun h => Or.inr (Or.inl h))
        · exact Or.inr (Or.inr hab)
      symBInnerCoherent := fun σ_b e hcB hgB => by
        have hcB₁ : Ω.containsSymB σ_b := by
          rcases hcB with hloc | han | hab
          · exact ((hmem_loc_iff (P := fun v => v.containsSymB σ_b = true)).mp (Or.inl hloc)).elim
              Or.inl (fun h => Or.inr (Or.inl h))
          · exact ((hmem_loc_iff (P := fun v => v.containsSymB σ_b = true)).mp (Or.inr han)).elim
              Or.inl (fun h => Or.inr (Or.inl h))
          · exact Or.inr (Or.inr hab)
        exact cspi_symBInnerCoherent_congr_eval (fun hev => hev_ghost_tr hev)
          e.inner e.valSym e.origTy (hcoh₁.symBInnerCoherent σ_b e hcB₁ hgB)
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨h_r, hr_r⟩ hpin => by
        obtain ⟨h₀, hr₀⟩ := hreloc_back h_r (.loanShr ℓ_root snap) hr_r
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh₁.pinCoherent ℓ_root snap H a_hi w u ⟨h₀, hr₀⟩ hpin
        exact ⟨τ_s, hres, a_l1, hrel, hev_tr hev⟩
      sglobCoherent := hcoh₁.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ' hbr heqEr hcar => by
        have hbr₁ : (∃ y vy, Ω.getLocal? y = some (.live vy) ∧ symValContainsBorrowShrTy ℓ ty_b vy) ∨
            (∃ w vw, Ω.getAnon? w = some vw ∧ symValContainsBorrowShrTy ℓ ty_b vw) ∨
            (∃ A ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
              (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
          rcases hbr with hloc | han | hab
          · exact ((hmem_loc_iff (P := fun v => symValContainsBorrowShrTy ℓ ty_b v)).mp (Or.inl hloc)).elim
              Or.inl (fun h => Or.inr (Or.inl h))
          · exact ((hmem_loc_iff (P := fun v => symValContainsBorrowShrTy ℓ ty_b v)).mp (Or.inr han)).elim
              Or.inl (fun h => Or.inr (Or.inl h))
          · exact Or.inr (Or.inr hab)
        rcases hcoh₁.shrLoanSnapEval ℓ ty_b τ' hbr₁ heqEr hcar with
          ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ | hsg | hdyn
        · obtain ⟨t', hf', ht', hr'⟩ := hfind_tr hf ht hr
          exact Or.inl ⟨t', snap, hf', ht', hr', a_snap, hev_tr hev⟩
        · exact Or.inr (Or.inl hsg)
        · exact Or.inr (Or.inr hdyn)
      resLoanSnapEval := fun ℓ ty_b τ' hbr heqEr hcar => by
        have hbr₁ := (hmem_loc_iff (P := fun v => symValContainsBorrowResTy ℓ ty_b v)).mp hbr
        obtain ⟨t_loan, snap, hf, ht, hr, a_snap, hev⟩ := hcoh₁.resLoanSnapEval ℓ ty_b τ' hbr₁ heqEr hcar
        obtain ⟨t', hf', ht', hr'⟩ := hfind_tr hf ht hr
        exact ⟨t', snap, hf', ht', hr', a_snap, hev_tr hev⟩ }
  have hallSyms_eq : ∀ s, s ∈ Ω₁.allSyms ↔ s ∈ Ω.allSyms := fun s => by
    simp only [mem_allSyms_iff_containsSym]
    exact hmem_three_iff
  have hcontainsSymB_eq : ∀ σ, Ω₁.containsSymB σ ↔ Ω.containsSymB σ := fun σ =>
    hmem_three_iff
  have hleaf₂ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₁ wit.Γ wit.Γ_symB wit.vals_symB env_exec :=
    ⟨fun s hs τ₀ => hleaf₁.1 s ((hallSyms_eq s).mp hs) τ₀,
     hleaf₁.2.1,
     fun σ e hcb hg => hleaf₁.2.2 σ e ((hcontainsSymB_eq σ).mp hcb) hg⟩
  have habs_eq₁ : Ω₁.abs = Ω.abs := rfl
  have hstat_eq₁ : Ω₁.staticLoans = Ω.staticLoans := rfl
  have hallLoans_sub : ∀ ℓ ∈ Ω₁.allLoans, ℓ ∈ Ω.allLoans := by
    intro ℓ hm; rw [mem_allLoans_iff_containsLoan] at hm ⊢
    rcases hm with hloc | han | hab | hst
    · exact ((hmem_loc_iff (P := fun v => v.containsLoan ℓ = true)).mp (Or.inl hloc)).elim
        Or.inl (fun h => Or.inr (Or.inl h))
    · exact ((hmem_loc_iff (P := fun v => v.containsLoan ℓ = true)).mp (Or.inr han)).elim
        Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl hab))
    · exact Or.inr (Or.inr (Or.inr hst))
  obtain ⟨ledger₂, hLedTrans, hsn_eq, hled_entries⟩ := cspi_localLedger_transport (Γ₂ := wit.Γ) (Ω₂ := Ω₁)
    (F_loc₂ := F_loc') (F_anon₂ := F_anon') wit.ledger
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel
        hosted := let ⟨h₀, hr₀⟩ := e.hosted; ⟨cssi_relocHole_to_anon loc u h₀, hreloc_read h₀ _ hr₀⟩
        hL := e.hL, hS := e.hS
        hsum := by rw [hphys_eq _ _ e.ℓ_phys]; exact e.hsum
        hshadow := hshadow_tr e.ℓ_root e.ℓ_phys e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := e.ownSnapToFrac })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hhost_shr_iff ℓ).mp h)
  obtain ⟨absLedger₂, hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω₁)
    (F_loc₂ := F_loc') (F_anon₂ := F_anon') (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (cancelledSym₂ := wit.callShrBag.cancelledFracSym)
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
    (fun e _ => by unfold stateShrFracSumSym; rw [hphys_eq _ id e.ℓ_root])
  have hqret₂ : ∀ e ∈ ledger₂.entries, e.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'
    exact hqret₁ e he
  have hls₂ : wit.localShrSide.Covers ledger₂ (some wit.callShrBag.addrPins) :=
    hls₁.transport_ledger fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'
      exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have has₂ : wit.absShrSide.Covers (absLedger₂.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) := by
    refine ⟨fun p hp => ?_, has₁.2⟩
    simp only [List.mem_map] at hp
    rcases hp with ⟨e', he', rfl⟩
    obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
    rw [h1, h2, h3, h4]
    exact has₁.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
  have hwandWf₁ : ∀ ws, CallShrWandsBag.WandListWf Ω ws wit.callShrBag.relays →
      CallShrWandsBag.WandListWf Ω₁ ws wit.callShrBag.relays := by
    intro ws; induction ws with
    | nil => exact id
    | cons w ws' ih =>
      unfold CallShrWandsBag.WandListWf; rw [habs_eq₁]
      exact fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, ih h9⟩
  have hfaf₂ : CallShrWandsBag.fAbsFreeCoherent Ω₁ wit.F_abs wit.F_abs_free wit.callShrBag :=
    ⟨by rw [habs_eq₁]; exact hfaf₁.1,
     ⟨hfaf₁.2.1.1, fun r hr =>
       ⟨fun hc => (hfaf₁.2.1.2 r hr).1
          ((mem_allLoans_iff_containsLoan _ _).mp (hallLoans_sub _ ((mem_allLoans_iff_containsLoan _ _).mpr hc))),
        (hfaf₁.2.1.2 r hr).2⟩⟩,
     by rw [habs_eq₁]; exact hfaf₁.2.2.1,
     hwandWf₁ _ hfaf₁.2.2.2⟩
  have hextP₂ : extPinHook Ω₁ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired :=
    hstab.of_abs_staticLoans_eq habs_eq₁ hstat_eq₁ hextP₁
  have hpin₂ : AllShrRefLoansPinned Ω₁ wit.Γ_symB wit.S wit.L (ledger₂.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun y vy hy ℓ hlr => ?_, fun w vw hw ℓ hlr => ?_, habs_eq₁ ▸ hpin₁.2.2.1, fun σ e hc hg => ?_, hsn_eq ▸ hpin₁.2.2.2.2⟩
    · by_cases hyx : y = loc
      · subst y; simp only [Ω₁, SymState.getLocal?_setLocal_self] at hy; cases hy
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hpin₁.1 y vy hy ℓ hlr
    · by_cases huu : w = u
      · subst w; change (Ω.setAnon u v_loc).getAnon? u = some vw at hw
        rw [SymState.getAnon?_setAnon_self] at hw; cases hw
        exact hpin₁.1 loc v_loc hget ℓ hlr
      · change (Ω.setAnon u v_loc).getAnon? w = some vw at hw
        rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hw
        exact hpin₁.2.1 w vw hw ℓ hlr
    · refine hpin₁.2.2.2.1 σ e (hc.imp_left fun hc₀ => ?_) hg
      rcases hc₀ with hloc | han | hab
      · exact ((hmem_loc_iff (P := fun v => v.containsSymB σ = true)).mp (Or.inl hloc)).elim
          Or.inl (fun h => Or.inr (Or.inl h))
      · exact ((hmem_loc_iff (P := fun v => v.containsSymB σ = true)).mp (Or.inr han)).elim
          Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr hab)
  have hwire₂ : CharonWireCoherent Ω₁ env_exec.innerOrigin wit.ectx :=
    hwire₁.perm (habs_eq₁ ▸ List.Perm.rfl)
  have hloanMutAt_iff : ∀ ℓ ty_m, hasLoanMutAt Ω₁ ℓ ty_m ↔ hasLoanMutAt Ω ℓ ty_m := by
    intro ℓ ty_m; unfold hasLoanMutAt
    exact hmem_three_iff
  have huns₂ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₁ :=
    ⟨fun ℓ e₁ e₂ len ⟨hm, ℓa, ea, la, hmL, hL⟩ =>
      huns₁.1 ℓ e₁ e₂ len ⟨hallLoans_sub ℓ hm, ℓa, ea, la, (hloanMutAt_iff ℓa _).mp hmL, hL⟩,
     fun ℓa ea la hmL hU A hA =>
      huns₁.2.1 ℓa ea la ((hloanMutAt_iff ℓa _).mp hmL) hU A (by rw [habs_eq₁] at hA; exact hA),
     fun ℓ ea la n hmL => huns₁.2.2.1 ℓ ea la n ((hloanMutAt_iff ℓ _).mp hmL),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 =>
      huns₁.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ ((hloanMutAt_iff ℓ₁ _).mp h1) ((hloanMutAt_iff ℓ₂ _).mp h2)⟩
  have hdag_tr : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_exec := by
    unfold InterpAbsDag
    iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hmut_d' : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁ := fun A₁ hA₁ e₁ he₁ ℓ v he hv => by
      obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d A₁ hA₁ e₁ he₁ ℓ v he hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ((hloanMutAt_iff ℓ ty).mp hty)⟩
      unfold loanMutEraseTyCompat at hcomp ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨w, vw⟩ hw => ?_⟩, hcomp.2⟩
      · have hy' := (Ω₁.getLocal?_eq_some_iff_mem_toList y sy).mpr hy
        by_cases hyx : y = loc
        · subst y; simp only [Ω₁, SymState.getLocal?_setLocal_self] at hy'; injection hy' with hs; subst hs
          rfl
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy'
          exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy')
      · have hw' := ((Ω.setAnon u v_loc).getAnon?_eq_some_iff_mem_toList w vw).mpr hw
        by_cases huu : w = u
        · subst w; rw [SymState.getAnon?_setAnon_self] at hw'; cases hw'
          exact hcomp.1.1 (loc, .live v_loc) ((Ω.getLocal?_eq_some_iff_mem_toList loc (.live v_loc)).mp hget)
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hw'
          exact hcomp.1.2 (w, vw) ((Ω.getAnon?_eq_some_iff_mem_toList w vw).mp hw')
    have hcoh_d' : ProjSlotTyCoherent Ω₁ := fun σ r τ₁ τ₂ h1 h2 => by
      have hsub_p : ∀ τ, SymStateProjTyAt Ω₁ σ r τ → SymStateProjTyAt Ω σ r τ := fun τ hp => by
        rcases hp with hab | ⟨hb, hreg⟩
        · exact Or.inl (by rw [habs_eq₁] at hab; exact hab)
        · refine Or.inr ⟨?_, hreg⟩
          rcases hb with hloc | han | hab
          · exact ((hmem_loc_iff (P := fun v => symValContainsSymBTy σ τ v)).mp
              (Or.inl hloc)).elim Or.inl (fun h => Or.inr (Or.inl h))
          · exact ((hmem_loc_iff (P := fun v => symValContainsSymBTy σ τ v)).mp
              (Or.inr han)).elim Or.inl (fun h => Or.inr (Or.inl h))
          · exact Or.inr (Or.inr hab)
      exact hcoh_d σ r τ₁ τ₂ (hsub_p τ₁ h1) (hsub_p τ₂ h2)
    isplitr
    · ipureintro
      exact ⟨by unfold EdgeResCtxWF SymState.AbsIdFresh SymState.containsAbsId at hwc_d ⊢; simpa only [habs_eq₁] using hwc_d,
        by unfold HandoffEdgesWF at hwe_d ⊢; simpa only [habs_eq₁] using hwe_d,
        hEnv_d, hcoh_d', hmut_d', hsr_d.mono_active hallLoans_sub,
        fun aid ha => hfr_d aid (by unfold SymState.AbsIdFresh SymState.containsAbsId at ha ⊢; simpa only [← habs_eq₁] using ha),
        fun ℓ hm => hio_d ℓ (hallLoans_sub ℓ hm),
        by simpa only [habs_eq₁] using hwu_d,
        by simpa only [habs_eq₁] using hru_d⟩
    · rw [habs_eq₁]; iexact HdagL
  iintro #Hsglob Hloc Han Hopt_u Hpoly HanMut #Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp #Hlb Hret
  have hgetStat_eq₁ : ∀ ℓ, Ω₁.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := fun _ => rfl
  obtain ⟨dynStatRes₂, hDynTrans⟩ := wit.dynStatRes.transport_congr
    (vals₂ := env_exec.vals) (Ω₂ := Ω₁) (hstatUniq := wit.dynStatRes.statUniq)
    (fun ℓ _ h _ => by rw [← hgetStat_eq₁ ℓ]; exact h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  let statRes₂ : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω₁.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries
      nodupLoans := wit.statRes.nodupLoans
      staticL := wit.statRes.staticL
      inView := fun x hx => by
        have h0 := wit.statRes.inView x hx
        rw [crateStaticView_getStaticLoan?_eq_some_iff] at h0 ⊢
        exact ⟨(hgetStat_eq₁ x.1.1).trans h0.1, h0.2⟩
      covers := fun ℓ ty h => wit.statRes.covers ℓ ty (by
        rw [crateStaticView_getStaticLoan?_eq_some_iff] at h ⊢
        exact ⟨(hgetStat_eq₁ ℓ).symm.trans h.1, h.2⟩) }
  let placePin₂ : BackSlotKey → List MrPlace :=
    match optApp with | some _ => wit.placePin | none => fun _ => []
  let slotResWit₂ : Option (CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes) :=
    match optApp with | some _ => wit.slotResWit | none => none
  let wit₂ : CharonStateWit sc γt Ω₁ env_exec :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := anonTy?', anonApp? := anonApp?'
      F_loc := F_loc', F_anon := F_anon', F_abs := wit.F_abs
      complSyms := wit.complSyms, llbcLoc := llbcLoc', llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := ledger₂
      callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLedger₂, statRes := statRes₂
      dynStatRes := dynStatRes₂, extShrRetired := wit.extShrRetired
      localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := placePin₂, slotResWit := slotResWit₂
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  have hpoly_old_congr :
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ⊢@{IProp GF}
        OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω := by
    apply (OwnAnonPolyVals_congr_ctx sc.env γt Ω ?_ ?_ ?_).1
    · intro w _ hw; have hne : w ≠ u := fun he => by subst w; rw [hnone] at hw; cases hw
      simp [anonTy?', hne]
    · intro w _ hw; have hne : w ≠ u := fun he => by subst w; rw [hnone] at hw; cases hw
      simp [anonApp?', hne]
    · intro w _ hw; have hne : w ≠ u := fun he => by subst w; rw [hnone] at hw; cases hw
      simp [llbcAnon', hne]
  have hpin_tr : ∀ ℓ w τ_in,
      NestedInnerAddrPins krate wit.L env_exec.innerOrigin wit.placePin ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
        NestedInnerAddrPins krate wit.L env_exec.innerOrigin placePin₂ ℓ (fun _ => 0) w τ_in := by
    intro ℓ w τ_in
    cases optApp with
    | some _ => exact .rfl
    | none =>
      unfold NestedInnerAddrPins
      exact (cssi_nestedInnerAddrPinsStep_to_empty wit.L env_exec.innerOrigin wit.placePin ℓ w τ_in (fun _ => 0)).2
  have hpoly_and_mut :
      (match optApp with
       | some t_u =>
         iprop(⌜SymTyAppCompat sc.env τ_loc t_u⌝ ∗
           ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u (wit.llbcLoc loc))
       | none =>
         AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
           sc.opaqueAdts sc.sglobSig Ω env_exec (fun _ => []) v_loc τ_loc (wit.llbcLoc loc)) -∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
      OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω₁ ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig anonTy?' placePin₂ Ω₁ env_exec anonApp?' llbcAnon' := by
    iintro Hopt Hpoly_in HanMut_in
    ihave Hpoly_old := hpoly_old_congr $$ Hpoly_in
    have hp_an := cspi_extTreeMap_insert_none_perm Ω.anons v_loc hnone
    have hanMut_rest :
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
        ([∗list] p ∈ Ω.anons.toList,
          AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig anonTy?' placePin₂ Ω₁ env_exec anonApp?' p.1 p.2 (llbcAnon' p.1)) := by
      unfold AnonMutPayloads
      apply BigSepL.bigSepL_mono
      intro _ ⟨w, vw⟩ hm
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList w vw).mpr (List.mem_of_getElem? hm)
      have hne : w ≠ u := fun he => by subst w; rw [hnone] at hu; cases hu
      unfold AnonMutSlot
      simp only [anonTy?', anonApp?', llbcAnon', hne, ↓reduceIte]
      cases wit.anonTy? w <;> cases wit.anonApp? w <;> try exact .rfl
      exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U
        sc.opaqueAdts sc.sglobSig _ (wit.llbcAnon w)
        (fun _ _ => rfl) (fun _ _ _ _ => .rfl) (fun _ _ _ _ _ _ hev => hev_tr hev)
        (fun _ _ _ => rfl) (fun _ _ _ _ h => h)
        (fun ℓ w₀ τ_in _ _ => hpin_tr ℓ w₀ τ_in)
    ihave HanMut_rest := hanMut_rest $$ HanMut_in
    have han_eq₁ : Ω₁.anons = (Ω.setAnon u v_loc).anons := rfl
    have hpoly_eq₁ : OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω₁ =
        OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' (Ω.setAnon u v_loc) := rfl
    cases optApp with
    | some t_u =>
      isplitl [Hopt Hpoly_old]
      · rw [hpoly_eq₁]
        iapply (OwnAnonPolyVals_insert_fresh sc.env γt anonTy?' anonApp?' llbcAnon' Ω v_loc hnone).2
        isplitl [Hopt]
        · rw [OwnAnonPolySlot_eq sc.env γt llbcAnon'
            (by simp [anonTy?'] : anonTy?' u = some τ_loc)
            (by simp [anonApp?'] : anonApp?' u = some t_u) v_loc]
          simp only [llbcAnon', ↓reduceIte]; iexact Hopt
        · iexact Hpoly_old
      · unfold AnonMutPayloads; rw [han_eq₁]
        dsimp only [SymState.setAnon]
        iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp_an).2
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitr [HanMut_rest]
        · dsimp only
          rw [AnonMutSlot_eq_emp_of_anonApp_some sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig anonTy?' placePin₂ Ω₁ env_exec
            (by simp [anonApp?'] : anonApp?' u = some t_u) v_loc (llbcAnon' u)]
          itrivial
        · iexact HanMut_rest
    | none =>
      isplitl [Hpoly_old]
      · rw [hpoly_eq₁]
        iapply (OwnAnonPolyVals_insert_fresh sc.env γt anonTy?' anonApp?' llbcAnon' Ω v_loc hnone).2
        isplitr [Hpoly_old]
        · rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt llbcAnon'
            (by simp [anonTy?'] : anonTy?' u = some τ_loc)
            (by simp [anonApp?'] : anonApp?' u = none) v_loc]
          itrivial
        · iexact Hpoly_old
      · unfold AnonMutPayloads; rw [han_eq₁]
        dsimp only [SymState.setAnon]
        iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp_an).2
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hopt]
        · dsimp only
          rw [AnonMutSlot_eq_of_anonApp_none sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig placePin₂ Ω₁ env_exec
            (by simp [anonTy?'] : anonTy?' u = some τ_loc)
            (by simp [anonApp?'] : anonApp?' u = none) v_loc (llbcAnon' u)]
          simp only [llbcAnon', ↓reduceIte]
          iapply (AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U
            sc.opaqueAdts sc.sglobSig τ_loc (wit.llbcLoc loc)
            (fun _ _ => rfl) (fun _ _ _ _ => .rfl) (fun _ _ _ _ _ _ hev => hev_tr hev)
            (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ => .rfl))
          iexact Hopt
        · iexact HanMut_rest
  icases (show _ -∗ OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
      OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω₁ ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig anonTy?' placePin₂ Ω₁ env_exec anonApp?' llbcAnon' from by
    cases optApp <;> exact hpoly_and_mut) $$ Hopt_u Hpoly HanMut with ⟨Hpoly₂, HanMut₂⟩
  iapply (CharonStateInterp_intro wit₂)
  unfold CharonStateInterpBody
  dsimp only [wit₂]
  isplitr; · ipureintro; exact hwf₂
  isplitr; · ipureintro; exact hcoh₂
  isplitr; · ipureintro; exact hinj₂
  isplitr; · ipureintro; exact ⟨hwire₂, hpin₂, huns₂, hleaf₂, hqret₂, hls₂, has₂, hsbf₁, hfaf₂, hextP₂⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly₂]; · iexact Hpoly₂
  isplitl [HanMut₂]; · iexact HanMut₂
  isplitr; · iexact Hbdp
  isplitl [Hdag]; · iapply hdag_tr; iexact Hdag
  isplitl [Hshr]; · unfold InterpAbsShrDagEager SymState.AbsIdFresh SymState.containsAbsId; simp only [habs_eq₁]; iexact Hshr
  isplitl [Hbag]; · iexact Hbag
  isplitl [Hled]; · iapply hLedTrans; iexact Hled
  isplitl [Habs]; · iapply hAbsTrans; iexact Habs
  isplitl [Hstat]; · dsimp only [statRes₂, StaticShrLoanReserve.inv]; iexact Hstat
  isplitl [Hdyn]; · iapply hDynTrans; iexact Hdyn
  iframe Hcomp Hlb Hret

/-- Alias matching `[P1-CSSC-3]` / `[P1-CSSC-4]` naming for Mode-B `StorageDead` re-assembly. -/
abbrev cssc_storageDead_moveToAnon_repack := @cssi_reassemble_stateInterp_storageDead_allocAnon

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Full 20-conjunct Phase-2 `CharonStateInterp` re-assembly after a plain/borrow-free write
    `(SymHole.localHole x C).write? Ω₁ v_new = some Ω₂` (`SetDiscriminant`, `.Deinit`, `BoxDerefTransmute`). -/
theorem cssi_reassemble_stateInterp_localHole_noLB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr' : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    {x : LocalId} {C : SymValCtx} {v_old v_new : SymVal}
    {F_loc' : LocalId → BorShrFracMap} {llbcLoc' : LocalId → LLBCVal}
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂)
    (hcoh₂ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₂ wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hleaf₂ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hF_ne : ∀ y, y ≠ x → F_loc' y = wit.F_loc y)
    (hF_x : F_loc' x = (wit.F_loc x).plugCtx C BorShrFracMap.empty)
    (hnsC : C.insideLoanShr = false)
    (hread : (SymHole.localHole x C).read? Ω₁ = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hnewLB : v_new.hasNoLoansOrBorrows = true)
    (hnewSymB : v_new.hasNoSymB = true)
    (_hnewNoSym : ∀ σ, v_new.containsSym σ = false)
    (hwrite : (SymHole.localHole x C).write? Ω₁ v_new = some Ω₂)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω₁ sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω₁ env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω₁ wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₁)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hls₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (has₁ : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsbf₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfaf₁ : CallShrWandsBag.fAbsFreeCoherent Ω₁ wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextP₁ : extPinHook Ω₁ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω₂ -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω₂ -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω₂ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' wit.llbcAnon Ω₂ -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω₁ -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr' Ω₂ env_exec extPinHook := by
  have hF_eq : F_loc' = fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y := by
    funext y
    by_cases hy : y = x
    · subst y; simp [hF_x]
    · simp [hy, hF_ne y hy]
  have ⟨habs_eq, hstat_eq⟩ : Ω₂.abs = Ω₁.abs ∧ Ω₂.staticLoans = Ω₁.staticLoans := by
    have hw := hwrite
    simp only [SymHole.write?] at hw
    cases hx : Ω₁.getLocal? x <;> simp [hx] at hw
    rename_i sx; cases sx <;> simp at hw
    rw [← hw.2]; exact ⟨rfl, rfl⟩
  rw [hF_eq]
  exact cspi_reassemble_stateInterp_localHole_noLB γt γf fr' env_exec wit
    hwf₁ hwf₂ hcoh₂ hleaf₂ (fun _ _ => rfl) hnsC hread hnoLB hnewLB hnewSymB hwrite
    (fun _ => rfl) hinj₁ hwire₁ hpin₁ huns₁ hqret₁ hls₁ has₁ hsbf₁ hfaf₁
    (hstab.of_abs_staticLoans_eq habs_eq hstat_eq hextP₁)

end StorageAndFrameHelpers

end Aeneas.IrisWP
