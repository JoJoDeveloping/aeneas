import Proofs.Aeneas.Elab.TranslateRvalAndCall

/-!
# Elaborated Body `ITree` Extractor & Statement Soundness (`M75c`)

Companion module to `Proofs/Aeneas/Elab/TranslateExprAndBody.lean` (`M75`) atop
`Proofs.Aeneas.Elab.TranslateRvalAndCall` and `Proofs.Aeneas.Elab.TranslateReorgAndStateRel`:

- `extractShallowBoxDropITree?` / `_sound`
- `extractArmWithJoinITree?` / `_sound`
- Mutual `evalSymStmtsITree?` / `evalSymIntArmsITree?` / `evalSymEnumArmsITree?` and
  `evalSymStmtsITree?_sound` (`SymEvalStmtsCharon`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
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
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: `evalSymStmtsITree?` & Soundness (`SymEvalStmtsCharon`) -/

section BodyITreeExtractor

/-- Extract Layer-1 `ITree` components for the 2-statement shallow `Box::drop` idiom. -/
def extractShallowBoxDropITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (tmpPl bPl destPl : MiniRust.LLBC.Reg.Place) (c : Call) :
    Option (SymState ×
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) ×
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) ×
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))) :=
  if !isShallowBoxDropCall krate c.func then none
  else match c.args with
  | [.Move tmpPl'] =>
    if dpPlaceLocalBeq tmpPl' tmpPl then
      match extractPlaceExprITree? krate opaqueAdts ctx Ω bPl with
      | some (sp_b, Ω_b, it_b) =>
        if !dagPrep_checkPlaceBounds Ω_b sp_b then none
        else match resolvePlace? Ω_b sp_b 16 with
        | some h_b =>
          if !noAliasedBoxDerefPtr Ω_b sp_b || h_b.insideLoanShr then none
          else match placeSymTy? krate ctx.aliasFuel bPl, h_b.read? Ω_b with
          | some (.box innerTy), some (.box (.bot innerTy')) =>
            if innerTy' != innerTy then none
            else match extractPlaceExprITree? krate opaqueAdts ctx Ω_b tmpPl with
            | some (.ofLocal tmpLoc, Ω_tmp, it_tmp) =>
              if !dagPrep_checkPlaceBounds Ω_tmp (.ofLocal tmpLoc) then none
              else match resolvePlace? Ω_tmp (.ofLocal tmpLoc) 16 with
              | some h_tmp =>
                if !noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) || h_tmp.insideLoanShr then none
                else match placeSymTy? krate ctx.aliasFuel tmpPl, h_tmp.read? Ω_tmp with
                | some (.ref _ (.box innerTy'') .Mut), some v_tmp_old =>
                  if innerTy'' != innerTy || !v_tmp_old.hasNoLoansOrBorrows then none
                  else match h_b.write? Ω_tmp (.bot (.box innerTy)) with
                  | some Ω₁ =>
                    match h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) with
                    | some Ω₂ =>
                      match extractPlaceExprITree? krate opaqueAdts ctx Ω₂ destPl with
                      | some (sp_dest, Ω_destPre, it_dest) =>
                        if !dagPrep_checkPlaceBounds Ω_destPre sp_dest then none
                        else match resolvePlace? Ω_destPre sp_dest 16 with
                        | some h_dest =>
                          if !noAliasedBoxDerefPtr Ω_destPre sp_dest || h_dest.insideLoanShr then none
                          else match placeSymTy? krate ctx.aliasFuel destPl, h_dest.read? Ω_destPre with
                          | some .unit, some v_dest_old =>
                            if v_dest_old.hasNoLoansOrBorrows then
                              (h_dest.write? Ω_destPre (.tuple [])).map (·, it_b, it_tmp, it_dest)
                            else none
                          | _, _ => none
                        | none => none
                      | none => none
                    | none => none
                  | none => none
                | _, _ => none
              | none => none
            | _ => none
          | _, _ => none
        | none => none
      | none => none
    else none
  | _ => none

def tebCheckShallowBoxDrop? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (tmpPl bPl destPl : MiniRust.LLBC.Reg.Place) (c : Call) : Option SymState :=
  if !isShallowBoxDropCall krate c.func then none
  else match c.args with
  | [.Move tmpPl'] =>
    if dpPlaceLocalBeq tmpPl' tmpPl then
      match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω bPl with
      | some (sp_b, Ω_b) =>
        if !dagPrep_checkPlaceBounds Ω_b sp_b then none
        else match resolvePlace? Ω_b sp_b 16 with
        | some h_b =>
          if !noAliasedBoxDerefPtr Ω_b sp_b || h_b.insideLoanShr then none
          else match placeSymTy? krate aliasFuel bPl, h_b.read? Ω_b with
          | some (.box innerTy), some (.box (.bot innerTy')) =>
            if innerTy' != innerTy then none
            else match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω_b tmpPl with
            | some (.ofLocal tmpLoc, Ω_tmp) =>
              if !dagPrep_checkPlaceBounds Ω_tmp (.ofLocal tmpLoc) then none
              else match resolvePlace? Ω_tmp (.ofLocal tmpLoc) 16 with
              | some h_tmp =>
                if !noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) || h_tmp.insideLoanShr then none
                else match placeSymTy? krate aliasFuel tmpPl, h_tmp.read? Ω_tmp with
                | some (.ref _ (.box innerTy'') .Mut), some v_tmp_old =>
                  if innerTy'' != innerTy || !v_tmp_old.hasNoLoansOrBorrows then none
                  else match h_b.write? Ω_tmp (.bot (.box innerTy)) with
                  | some Ω₁ =>
                    match h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) with
                    | some Ω₂ =>
                      match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₂ destPl with
                      | some (sp_dest, Ω_destPre) =>
                        if !dagPrep_checkPlaceBounds Ω_destPre sp_dest then none
                        else match resolvePlace? Ω_destPre sp_dest 16 with
                        | some h_dest =>
                          if !noAliasedBoxDerefPtr Ω_destPre sp_dest || h_dest.insideLoanShr then none
                          else match placeSymTy? krate aliasFuel destPl, h_dest.read? Ω_destPre with
                          | some .unit, some v_dest_old =>
                            if v_dest_old.hasNoLoansOrBorrows then h_dest.write? Ω_destPre (.tuple []) else none
                          | _, _ => none
                        | none => none
                      | none => none
                    | none => none
                  | none => none
                | _, _ => none
              | none => none
            | _ => none
          | _, _ => none
        | none => none
      | none => none
    else none
  | _ => none

theorem extractShallowBoxDropITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {argCount : Nat} {Ω Ω₃ : SymState} {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : Call}
    {uw : Block} {rest : List Statement} {post : SymPost}
    {it_rest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hsh : tebCheckShallowBoxDrop? krate opaqueAdts ctx.aliasFuel Ω tmpPl bPl destPl c = some Ω₃)
    (hrest : StaticLoansMono Ω Ω₃ →
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₃ (.stmts rest) post it_rest) :
    ∃ it_b it_tmp it_dest,
      extractShallowBoxDropITree? krate opaqueAdts ctx Ω tmpPl bPl destPl c = some (Ω₃, it_b, it_tmp, it_dest) ∧
      StaticLoansMono Ω Ω₃ ∧
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest)) post
        (fun env => do
          let env₁ ← it_b env
          let env₂ ← it_tmp env₁
          let env₃ ← it_dest env₂
          it_rest env₃) := by
  dsimp only [tebCheckShallowBoxDrop?] at hsh
  obtain ⟨hdrop', hsh1⟩ := dp_ite_none_some hsh; clear hsh
  have hdrop : isShallowBoxDropCall krate c.func = true := by simpa using hdrop'
  cases hargs : c.args with
  | nil => rw [hargs] at hsh1; cases hsh1
  | cons a₀ as' =>
    cases as' with
    | cons _ _ => cases a₀ <;> (rw [hargs] at hsh1; cases hsh1)
    | nil =>
      cases a₀ with
      | Move tmpPl' =>
        rw [hargs] at hsh1; dsimp only at hsh1
        obtain ⟨htmpEq, hsh2⟩ := dp_ite_some hsh1; clear hsh1
        have htmpEq' := dpPlaceLocalBeq_sound htmpEq
        subst tmpPl'
        cases hb : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω bPl with
        | none => rw [hb] at hsh2; cases hsh2
        | some pb =>
          rcases pb with ⟨sp_b, Ω_b⟩; rw [hb] at hsh2; dsimp only at hsh2
          obtain ⟨hbB', hsh3⟩ := dp_ite_none_some hsh2; clear hsh2
          have hbB : dagPrep_checkPlaceBounds Ω_b sp_b = true := by simpa using hbB'
          cases hrb : resolvePlace? Ω_b sp_b 16 with
          | none => rw [hrb] at hsh3; cases hsh3
          | some h_b =>
            rw [hrb] at hsh3; dsimp only at hsh3
            obtain ⟨hbBx', hsh4⟩ := dp_ite_none_some hsh3; clear hsh3
            have hbBx : noAliasedBoxDerefPtr Ω_b sp_b = true ∧ h_b.insideLoanShr = false := by
              simpa [Bool.or_eq_false_iff] using hbBx'
            cases htyb : placeSymTy? krate ctx.aliasFuel bPl with
            | none => rw [htyb] at hsh4; cases hsh4
            | some tyb =>
              cases tyb with
              | box innerTy =>
                cases hrdb : h_b.read? Ω_b with
                | none => rw [htyb, hrdb] at hsh4; cases hsh4
                | some vb =>
                  cases vb with
                  | box vbi =>
                    cases vbi with
                    | bot innerTy' =>
                      rw [htyb, hrdb] at hsh4; dsimp only at hsh4
                      obtain ⟨hi1, hsh5⟩ := dp_ite_none_some hsh4; clear hsh4
                      have hi1' : innerTy' = innerTy := by simpa [bne_eq_false_iff_eq] using hi1
                      subst innerTy'
                      cases htmp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω_b tmpPl with
                      | none => rw [htmp] at hsh5; cases hsh5
                      | some ptmp =>
                        rcases ptmp with ⟨⟨r_tmp, proj_tmp⟩, Ω_tmp⟩
                        cases r_tmp with
                        | global _ => rw [htmp] at hsh5; cases hsh5
                        | loc tmpLoc =>
                          cases proj_tmp with
                          | cons _ _ => rw [htmp] at hsh5; cases hsh5
                          | nil =>
                            rw [htmp] at hsh5; dsimp only at hsh5
                            obtain ⟨htmpB', hsh6⟩ := dp_ite_none_some hsh5; clear hsh5
                            have htmpB : dagPrep_checkPlaceBounds Ω_tmp (.ofLocal tmpLoc) = true := by
                              simpa using htmpB'
                            cases hrtmp : resolvePlace? Ω_tmp (.ofLocal tmpLoc) 16 with
                            | none => rw [hrtmp] at hsh6; cases hsh6
                            | some h_tmp =>
                              rw [hrtmp] at hsh6; dsimp only at hsh6
                              obtain ⟨htmpBx', hsh7⟩ := dp_ite_none_some hsh6; clear hsh6
                              have htmpBx : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true ∧ h_tmp.insideLoanShr = false := by
                                simpa [Bool.or_eq_false_iff] using htmpBx'
                              cases htyt : placeSymTy? krate ctx.aliasFuel tmpPl with
                              | none => rw [htyt] at hsh7; cases hsh7
                              | some tyt =>
                                cases tyt with
                                | ref ρ_t inner_t rk_t =>
                                  cases inner_t with
                                  | box innerTy'' =>
                                    cases rk_t with
                                    | Shared => rw [htyt] at hsh7; cases hsh7
                                    | Mut =>
                                      cases hrdt : h_tmp.read? Ω_tmp with
                                      | none => rw [htyt, hrdt] at hsh7; cases hsh7
                                      | some v_tmp_old =>
                                        rw [htyt, hrdt] at hsh7; dsimp only at hsh7
                                        obtain ⟨hcT, hsh8⟩ := dp_ite_none_some hsh7; clear hsh7
                                        have hcT' : innerTy'' = innerTy ∧ v_tmp_old.hasNoLoansOrBorrows = true := by
                                          simpa [Bool.or_eq_false_iff, bne_eq_false_iff_eq] using hcT
                                        obtain ⟨heqT, htmpNoLB⟩ := hcT'
                                        subst innerTy''
                                        cases hw1 : h_b.write? Ω_tmp (.bot (.box innerTy)) with
                                        | none => rw [hw1] at hsh8; cases hsh8
                                        | some Ω₁ =>
                                          rw [hw1] at hsh8; dsimp only at hsh8
                                          cases hw2 : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) with
                                          | none => rw [hw2] at hsh8; cases hsh8
                                          | some Ω₂ =>
                                            rw [hw2] at hsh8; dsimp only at hsh8
                                            cases hd : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₂ destPl with
                                            | none => rw [hd] at hsh8; cases hsh8
                                            | some pd =>
                                              rcases pd with ⟨sp_dest, Ω_destPre⟩; rw [hd] at hsh8; dsimp only at hsh8
                                              obtain ⟨hdB', hsh9⟩ := dp_ite_none_some hsh8; clear hsh8
                                              have hdB : dagPrep_checkPlaceBounds Ω_destPre sp_dest = true := by
                                                simpa using hdB'
                                              cases hrd : resolvePlace? Ω_destPre sp_dest 16 with
                                              | none => rw [hrd] at hsh9; cases hsh9
                                              | some h_dest =>
                                                rw [hrd] at hsh9; dsimp only at hsh9
                                                obtain ⟨hdBx', hsh10⟩ := dp_ite_none_some hsh9; clear hsh9
                                                have hdBx : noAliasedBoxDerefPtr Ω_destPre sp_dest = true ∧ h_dest.insideLoanShr = false := by
                                                  simpa [Bool.or_eq_false_iff] using hdBx'
                                                cases htyd : placeSymTy? krate ctx.aliasFuel destPl with
                                                | none => rw [htyd] at hsh10; cases hsh10
                                                | some tyd =>
                                                  cases tyd with
                                                  | tuple ts_u =>
                                                    cases ts_u with
                                                    | cons _ _ => rw [htyd] at hsh10; cases hsh10
                                                    | nil =>
                                                      cases hrdd : h_dest.read? Ω_destPre with
                                                      | none => rw [htyd, hrdd] at hsh10; cases hsh10
                                                      | some v_dest_old =>
                                                        rw [htyd, hrdd] at hsh10; dsimp only at hsh10
                                                        obtain ⟨hdNoLB, hw3⟩ := dp_ite_some hsh10
                                                        obtain ⟨it_b, hexb, hm1, heb⟩ := extractPlaceExprITree?_sound ctx hsglob hb
                                                        obtain ⟨it_tmp, hext, hm2, het⟩ := extractPlaceExprITree?_sound ctx
                                                          (StaticGlobalSigValid.mono hsglob hm1) htmp
                                                        have hm3 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw1)
                                                        have hm4 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw2)
                                                        obtain ⟨it_dest, hexd, hm5, hed⟩ := extractPlaceExprITree?_sound ctx
                                                          (StaticGlobalSigValid.mono hsglob (((hm1.trans hm2).trans hm3).trans hm4)) hd
                                                        have hm6 := staticLoans_eq_imp_mono (SymHole.write?_staticLoans_eq hw3)
                                                        have hmAll := ((((hm1.trans hm2).trans hm3).trans hm4).trans hm5).trans hm6
                                                        refine ⟨it_b, it_tmp, it_dest, ?_, hmAll, .shallowBoxDrop hdrop hargs
                                                          heb (dagPrep_checkPlaceBounds_sound hbB) (resolvePlace?_sound hrb) hbBx.1 hbBx.2 htyb hrdb
                                                          het (dagPrep_checkPlaceBounds_sound htmpB) (resolvePlace?_sound hrtmp)
                                                          htmpBx.1 htmpBx.2 ⟨ρ_t, htyt⟩ hrdt htmpNoLB hw1 hw2
                                                          hed (dagPrep_checkPlaceBounds_sound hdB) (resolvePlace?_sound hrd)
                                                          hdBx.1 hdBx.2 htyd hrdd hdNoLB hw3 (hrest hmAll)⟩
                                                        dsimp only [extractShallowBoxDropITree?]
                                                        simp only [hdrop, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hargs,
                                                          htmpEq, hexb, hbB, hrb, hbBx.1, hbBx.2, Bool.or_self, htyb, hrdb,
                                                          bne_self_eq_false, hext, htmpB, hrtmp, htmpBx.1, htmpBx.2, htyt, hrdt,
                                                          htmpNoLB, hw1, hw2, hexd, hdB, hrd, hdBx.1, hdBx.2, htyd, hrdd, hdNoLB, hw3,
                                                          Option.map_some]
                                                  | _ => rw [htyd] at hsh10; cases hsh10
                                  | _ => rw [htyt] at hsh7; cases hsh7
                                | _ => rw [htyt] at hsh7; cases hsh7
                    | _ => rw [htyb, hrdb] at hsh4; cases hsh4
                  | _ => rw [htyb, hrdb] at hsh4; cases hsh4
              | _ => rw [htyb] at hsh4; cases hsh4
      | _ => rw [hargs] at hsh1; cases hsh1

/-- Extract the post-weakened branch `ITree` for a `Switch` arm with optional join trace. -/
noncomputable def extractArmWithJoinITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω_in : SymState)
    (joinState? armEnd? : Option SymState) (joinRel : List StateRelStep) (post : SymPost)
    (extractArm : SymPost → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) :
    Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :=
  match joinState?, armEnd? with
  | some Ω_join, some Ω_e =>
    if Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω_in Ω_e then
      match extractArm (post.withNormal Ω_e), extractStateRelTraceITree? krate opaqueAdts ctx Ω_e joinRel with
      | some it_arm, some (Ω_end, xf_join) =>
        if Ω_end.beq Ω_join then
          some (tebWrapPostWeaken ctx (fun | .cont_normal => xf_join | _ => fun env => pure env) it_arm)
        else none
      | _, _ => none
    else none
  | some _, none =>
    (extractArm { post with normal? := none }).map
      (tebWrapPostWeaken ctx (fun _ env => pure env))
  | _, _ => extractArm { post with normal? := none }

theorem extractArmWithJoinITree?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω_in : SymState} {ss : List Statement}
    {joinState? armEnd? : Option SymState} {joinRel : List StateRelStep} {post : SymPost}
    {checkArm : SymPost → Bool}
    {extractArm : SymPost → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    (halive : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }))
    (hsglob : StaticGlobalSigValid Ω_in sglob)
    (hchk :
      (match joinState?, armEnd? with
       | some Ω_join, some Ω_e =>
         Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω_in Ω_e &&
         checkArm (post.withNormal Ω_e) &&
         match checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω_e joinRel with
         | some Ω_end => Ω_end.beq Ω_join
         | none => false
       | _, _ => checkArm { post with normal? := none }) = true)
    (harm : ∀ post', SymPostAlive post' → checkArm post' = true →
      ∃ it, extractArm post' = some it ∧
        SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_in (.stmts ss) post' it) :
    ∃ it,
      extractArmWithJoinITree? krate opaqueAdts ctx Ω_in joinState? armEnd? joinRel post extractArm = some it ∧
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_in (.stmts ss)
        (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }) it := by
  have haliveClear : SymPostAlive { post with normal? := none } := fun o Ω₁ ho => by
    cases joinState? with
    | none =>
      cases o with
      | cont_normal => simp [SymPost.get] at ho
      | brk d => exact halive (.brk d) _ ho
      | cont_loop d => exact halive (.cont_loop d) _ ho
      | ret => exact halive .ret _ ho
    | some Ω_j =>
      cases o with
      | cont_normal => simp [SymPost.get] at ho
      | brk d => exact halive (.brk d) _ ho
      | cont_loop d => exact halive (.cont_loop d) _ ho
      | ret => exact halive .ret _ ho
  cases joinState? with
  | none =>
    cases armEnd? with
    | none => exact harm { post with normal? := none } haliveClear hchk
    | some _ => exact harm { post with normal? := none } haliveClear hchk
  | some Ω_join =>
    cases armEnd? with
    | none =>
      obtain ⟨it, hex, hit⟩ := harm { post with normal? := none } haliveClear hchk
      refine ⟨_, ?_, .postWeaken (xf := fun _ env => pure env) hit (fun o Ω₁ ho => by
        cases o with
        | cont_normal => simp [SymPost.get] at ho
        | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.brk d) _ ho)⟩
        | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.cont_loop d) _ ho)⟩
        | ret => exact ⟨Ω₁, ho, .nil Ω₁ (halive .ret _ ho)⟩)⟩
      simp only [extractArmWithJoinITree?, hex, Option.map_some]; rfl
    | some Ω_e =>
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨halE, hmonoE⟩, hcArm⟩, htr⟩
      cases hrel : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω_e joinRel with
      | none => rw [hrel] at htr; cases htr
      | some Ω_end =>
        rw [hrel] at htr
        have halE' : SymPostAlive (post.withNormal Ω_e) := fun o Ω₁ ho => by
          cases o with
          | cont_normal =>
            simp only [SymPost.get_withNormal_normal, Option.some.injEq] at ho; subst ho
            exact SymState.checkBoxDerefPtrsAlive_sound halE
          | brk d => exact haliveClear (.brk d) _ ho
          | cont_loop d => exact haliveClear (.cont_loop d) _ ho
          | ret => exact haliveClear .ret _ ho
        obtain ⟨it, hex, hit⟩ := harm (post.withNormal Ω_e) halE' hcArm
        obtain ⟨xf_join, hexJ, _, hxf⟩ := extractStateRelTraceITree?_sound ctx
          (StaticGlobalSigValid.mono hsglob (tebStaticLoansMonoB_sound hmonoE)) hrel
        have heq := SymState.beq_sound htr
        have hxf' : StateRelWithEnv krate opaqueAdts ctx sglob Ω_e Ω_join xf_join := heq ▸ hxf
        refine ⟨_, ?_, .postWeaken hit (tebPostRefines_normalStepNoNorm haliveClear hxf')⟩
        simp only [extractArmWithJoinITree?, halE, hmonoE, Bool.and_self, ↓reduceIte, hex, hexJ, htr]; rfl

mutual
  /-- Total `ITree` body extractor mirroring `checkSymStmts?` 1-to-1 (`M75`). -/
  noncomputable def evalSymStmtsITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω : SymState) : List Statement → List SymStmtCert → SymPost →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))
    | [], [], post =>
      match post.normal? with
      | some Ω_tgt => if Ω.beq Ω_tgt then some (fun env => pure (.normal env)) else none
      | none => none
    | s :: ss, c :: cs, post =>
      match extractPreITree? krate opaqueAdts ctx Ω (tebPreReorgOf c) (tebPreRelOf c) with
      | none => none
      | some (Ω₀, xfR, xfS) =>
        let wrapPre (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :
            SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)) :=
          fun env => xfR env >>= fun env₁ => xfS env₁ >>= it
        match s with
        | .Assign tmpPl rv =>
          match c with
          | .shallowBoxDrop _ _ =>
            match rv, ss with
            | .Ref bPl .Mut, .Call cCall destPl _uw :: rest =>
              match extractShallowBoxDropITree? krate opaqueAdts ctx Ω₀ tmpPl bPl destPl cCall with
              | none => none
              | some (Ω₃, it_b, it_tmp, it_dest) =>
                (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  Ω₃ rest cs post).map fun it_rest =>
                  wrapPre fun env => do
                    let env₁ ← it_b env
                    let env₂ ← it_tmp env₁
                    let env₃ ← it_dest env₂
                    it_rest env₃
            | _, _ => none
          | .plain _ _ postRel =>
            match extractStraightStepITree? krate opaqueAdts ctx dropOracle callOracle spec argCount Ω₀ s postRel with
            | none => none
            | some (Ω_fin, it_s) =>
              (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                Ω_fin ss cs post).map fun it_ss =>
                wrapPre fun env => do
                  match ← it_s env with
                  | .normal env' => it_ss env'
                  | .brk d env' => pure (.brk d env')
                  | .contLoop d env' => pure (.contLoop d env')
                  | .ret env' => pure (.ret env')
          | _ => none
        | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
        | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
          match c with
          | .plain _ _ postRel =>
            match extractStraightStepITree? krate opaqueAdts ctx dropOracle callOracle spec argCount Ω₀ s postRel with
            | none => none
            | some (Ω_fin, it_s) =>
              (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                Ω_fin ss cs post).map fun it_ss =>
                wrapPre fun env => do
                  match ← it_s env with
                  | .normal env' => it_ss env'
                  | .brk d env' => pure (.brk d env')
                  | .contLoop d env' => pure (.contLoop d env')
                  | .ret env' => pure (.ret env')
          | _ => none
        | .Return =>
          if !cs.isEmpty then none
          else match c with
          | .plain _ _ postRel =>
            match Ω₀.getLocal? 0, post.ret? with
            | some (.live v_ret), some Ω_end =>
              if v_ret.isOwnedReturned then
                match extractStateRelTraceITree? krate opaqueAdts ctx Ω₀ postRel with
                | some (Ω', xf) =>
                  if Ω'.beq Ω_end then
                    some (wrapPre (tebWrapPostWeaken ctx (fun | .ret => xf | _ => fun env => pure env)
                      (fun env => pure (.ret env))))
                  else none
                | none => none
              else none
            | _, _ => none
          | .retPrep _ _ prepFuel =>
            match initRes?, post.ret? with
            | some initRes, some Ω_end =>
              match prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
              | some prepRes =>
                if prepRes.endState.beq Ω_end then
                  match extractReorgTraceITree? krate opaqueAdts ctx Ω₀ prepRes.reorgTrace with
                  | some (m, xfR2) =>
                    if m.beq prepRes.midState then
                      match prepRes.midState.getLocal? 0 with
                      | some (.live v_ret) =>
                        if v_ret.isOwnedReturned then
                          match extractStateRelTraceITree? krate opaqueAdts ctx prepRes.midState prepRes.stateRelTrace with
                          | some (e, xfS2) =>
                            if e.beq prepRes.endState then
                              some (wrapPre fun env => xfR2 env >>=
                                (tebWrapPostWeaken ctx (fun | .ret => xfS2 | _ => fun env => pure env)
                                  (fun env => pure (.ret env))))
                            else none
                          | none => none
                        else none
                      | _ => none
                    else none
                  | none => none
                else none
              | none => none
            | _, _ => none
          | _ => none
        | .Break d =>
          match c, post.brk d with
          | .plain _ _ [], some Ω_b =>
            if Ω₀.beq Ω_b then some (wrapPre fun env => pure (.brk d env)) else none
          | _, _ => none
        | .Continue d =>
          match c, post.cont d with
          | .plain _ _ [], some Ω_c =>
            if Ω₀.beq Ω_c then some (wrapPre fun env => pure (.contLoop d env)) else none
          | _, _ => none
        | .Panic _ _ | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _ =>
          match c with
          | .plain _ _ [] =>
            let it_div : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)) := match s with
              | .Panic _ _ | .UnwindTerminate _ | .UnwindResume => fun _ => Aeneas.ITree.panic
              | .UndefinedBehavior => fun _ => Aeneas.ITree.ub "LLBC UndefinedBehavior"
              | .Unsupported tag => fun _ => Aeneas.ITree.ub ("LLBC Unsupported: " ++ tag)
              | _ => fun _ => Aeneas.ITree.panic
            some (wrapPre it_div)
          | _ => none
        | .Switch data branches =>
          let finishSw (joinState? : Option SymState)
              (it_sw : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :=
            match joinState? with
            | some Ω_j =>
              if Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j then
                (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  Ω_j ss cs post).map fun it_ss =>
                  wrapPre fun env => do
                    match ← it_sw env with
                    | .normal env' => it_ss env'
                    | .brk d env' => pure (.brk d env')
                    | .contLoop d env' => pure (.contLoop d env')
                    | .ret env' => pure (.ret env')
              else none
            | none => if cs.isEmpty then some (wrapPre it_sw) else none
          match c with
          | .switchConcrete _ _ armCerts armEnd? joinState? joinRel =>
            let tryBool : Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :=
              match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
              | some (.bool b, ⟨.scalar .Bool, Ω₁, it_s⟩) =>
                let idx := switchTargetIdx data.branches data.fallback fun c =>
                  match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false
                match hget : branches[idx]? with
                | some blk =>
                  have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches :=
                    teb_sizeOf_blk_lt_stmt hget
                  (extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
                    (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                      Ω₁ blk.statements armCerts)).map fun it_br =>
                    fun env => do let (env₁, _) ← it_s env; it_br env₁
                | none => none
              | _ => none
            let tryEnum : Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :=
              match data.scrutinee with
              | .Copy pl =>
                match extractPlaceExprITree? krate opaqueAdts ctx Ω₀ pl with
                | some (sp, Ω₁, it_pl) =>
                  if !dagPrep_checkPlaceBounds Ω₁ sp then none
                  else match resolvePlaceRead? Ω₁ sp 16 with
                  | some t =>
                    if !t.isHoleTarget then none
                    else match t.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
                    | some v_raw, some adtTy =>
                      match v_raw.stripLoans with
                      | .variant tyId vid disc fs =>
                        if !valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy then none
                        else
                          let idx := switchTargetIdx data.branches data.fallback fun c =>
                            match constExprMatchInt? krate c with | some n => n == disc | none => false
                          match hget : branches[idx]? with
                          | some blk =>
                            have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches :=
                              teb_sizeOf_blk_lt_stmt hget
                            (extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
                              (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                                Ω₁ blk.statements armCerts)).map fun it_br =>
                              fun env => do let env₁ ← it_pl env; it_br env₁
                          | none => none
                      | _ => none
                    | _, _ => none
                  | none => none
                | none => none
              | _ => none
            match tryBool.orElse (fun _ => tryEnum) with
            | some it_sw => finishSw joinState? it_sw
            | none => none
          | .switchSym _ _ tCerts fCerts tEnd? fEnd? joinState? tRel fRel =>
            match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
            | some (.sym _ (.scalar .Bool), ⟨.scalar .Bool, Ω₁, it_s⟩) =>
              let idxT := switchTargetIdx data.branches data.fallback fun c =>
                match constExprMatchInt? krate c with | some n => n == 1 | none => false
              let idxF := switchTargetIdx data.branches data.fallback fun c =>
                match constExprMatchInt? krate c with | some n => n == 0 | none => false
              match hT : branches[idxT]?, hF : branches[idxF]? with
              | some blkT, some blkF =>
                have : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hT
                have : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hF
                match extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? tEnd? tRel post
                        (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                          Ω₁ blkT.statements tCerts),
                      extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? fEnd? fRel post
                        (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                          Ω₁ blkF.statements fCerts) with
                | some it_T, some it_F =>
                  finishSw joinState? fun env => do
                    let (env₁, a_b) ← it_s env
                    let b : Bool := cast ctx.carrier_bool a_b
                    if b then it_T env₁ else it_F env₁
                | _, _ => none
              | _, _ => none
            | _ => none
          | .switchInt _ _ armCerts defCerts armEnds? defEnd? joinState? armRels defRel =>
            match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
            | some (_, ⟨.scalar (.Integer ity), Ω₁, it_s⟩) =>
              match hD : branches[data.fallback]? with
              | some blkD =>
                have : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hD
                match evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                        Ω₁ data.branches branches armCerts armEnds? joinState? armRels post,
                      extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? defEnd? defRel post
                        (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                          Ω₁ blkD.statements defCerts) with
                | some it_arms, some it_def =>
                  finishSw joinState? fun env => do
                    let (env₁, a_i) ← it_s env
                    match carrierToScalarVal? ctx (.Integer ity) a_i with
                    | some sv =>
                      match sv.intVal? with
                      | some n =>
                        match it_arms.find? (fun p => p.1 == n) with
                        | some (_, it_k) => it_k env₁
                        | none => it_def env₁
                      | none => Aeneas.ITree.ub "non-integer scalar in switchInt"
                    | none => Aeneas.ITree.ub "invalid scalar carrier in switchInt"
                | _, _ => none
              | none => none
            | _ => none
          | .switchEnumSym _ _ armCerts armEnds? joinState? armRels =>
            match data.scrutinee with
            | .Copy pl =>
              match extractPlaceExprITree? krate opaqueAdts ctx Ω₀ pl with
              | some (sp, Ω₁, it_pl) =>
                if !dagPrep_checkPlaceBounds Ω₁ sp then none
                else match resolvePlace? Ω₁ sp 16 with
                | some h_scrut =>
                  match h_scrut.read? Ω₁ with
                  | some (.sym σ (.adt tyId rs ts cs_adt trs)) | some (.symB σ (.adt tyId rs ts cs_adt trs)) =>
                    match expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                    | some enumBranches =>
                      match evalSymEnumArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount
                              initRes? Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds?
                              joinState? armRels post with
                      | some it_arms =>
                        finishSw joinState? fun env => do
                          let env₁ ← it_pl env
                          match env₁.vals σ (.adt tyId rs ts cs_adt trs) with
                          | none => Aeneas.ITree.ub "missing sym enum"
                          | some a_enum =>
                            match ctx.adtCodec.unpackVariant? tyId rs ts cs_adt trs a_enum with
                            | none => Aeneas.ITree.ub "invalid enum variant"
                            | some (_vid, d, ⟨fieldTys, tup⟩) =>
                              let env₁' := match h_scrut.read? Ω₁ with
                                | some (.symB _ _) =>
                                  match enumBranches.find? (fun br => br.disc == d) with
                                  | some br =>
                                    prePackAdtBacks ctx Ω₁.abs σ tyId rs ts cs_adt trs (some br.variantId)
                                      fieldTys tup br.fields env₁
                                  | none => env₁
                                | _ => env₁
                              match it_arms.find? (fun p => p.1 == d) with
                              | some (_, it_br_fn) => it_br_fn (unpackRightProd ctx fieldTys tup) env₁'
                              | none => Aeneas.ITree.ub "missing sym enum arm"
                      | none => none
                    | none => none
                  | _ => none
                | none => none
              | none => none
            | _ => none
          | _ => none
        | .Loop body =>
          match c with
          | .loop _ _ invState initRel bodyCerts brk0Join? =>
            match extractStateRelTraceITree? krate opaqueAdts ctx Ω₀ initRel with
            | none => none
            | some (Ω_i, xf_init) =>
              if !Ω_i.beq invState then none
              else
                let postLoop := match brk0Join? with
                  | some Ω_a => post.withNormal Ω_a | none => { post with normal? := none }
                have : sizeOf body.statements < 1 + sizeOf body := teb_sizeOf_loop_lt_stmt body
                match evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                        invState body.statements bodyCerts (postLoop.enterLoop invState) with
                | none => none
                | some it_body =>
                  let it_loop : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)) :=
                    fun env => do
                      let env_inv ← xf_init env
                      Aeneas.ITree.loop (fun env_cur => do
                        match ← it_body env_cur with
                        | .normal env' => pure (.inl env')
                        | .contLoop 0 env' => pure (.inl env')
                        | .brk 0 env' => pure (.inr (.normal env'))
                        | .brk (d + 1) env' => pure (.inr (.brk d env'))
                        | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
                        | .ret env' => pure (.inr (.ret env'))) env_inv
                  match brk0Join? with
                  | some Ω_a =>
                    if Ω_a.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_a then
                      (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                        Ω_a ss cs post).map fun it_ss =>
                        wrapPre fun env => do
                          match ← it_loop env with
                          | .normal env' => it_ss env'
                          | .brk d env' => pure (.brk d env')
                          | .contLoop d env' => pure (.contLoop d env')
                          | .ret env' => pure (.ret env')
                    else none
                  | none => if cs.isEmpty then some (wrapPre it_loop) else none
          | _ => none
    | _, _, _ => none
  termination_by ss _ _ => (sizeOf ss, 0)
  decreasing_by
    all_goals (simp_wf; exact Prod.Lex.left _ _ (by omega))

  noncomputable def evalSymIntArmsITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω₁ : SymState) (rem : List (ConstExpr × Nat)) (allBranches : List Block)
      (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost) :
      Option (List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))) :=
    match rem, armCerts, armEnds?, armRels with
    | [], [], [], [] => some []
    | (c, brIdx) :: rest, ac :: acs, ae :: aes, ar :: ars =>
      match constExprMatchInt? krate c, hblk : allBranches[brIdx]? with
      | some k, some blk =>
        have : sizeOf blk.statements < sizeOf allBranches := by
          have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
        match extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? ae ar post
                (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  Ω₁ blk.statements ac),
              evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                Ω₁ rest allBranches acs aes joinState? ars post with
        | some it_k, some restArms => some ((k, it_k) :: restArms)
        | _, _ => none
      | _, _ => none
    | _, _, _, _ => none
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))

  noncomputable def evalSymEnumArmsITree? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω₁ : SymState) (rem : List ExpandEnumBranch) (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List Block) (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost) :
      Option (List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))) :=
    match rem, armCerts, armEnds?, armRels with
    | [], [], [], [] => some []
    | br :: rest, ac :: acs, ae :: aes, ar :: ars =>
      let idx := switchTargetIdx dataBranches fallback fun c =>
        match constExprMatchInt? krate c with | some n => n == br.disc | none => false
      match hblk : allBranches[idx]? with
      | some blk =>
        have : sizeOf blk.statements < sizeOf allBranches := by
          have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
        if tebStaticLoansMonoB Ω₁ br.state then
          match extractArmWithJoinITree? krate opaqueAdts ctx br.state joinState? ae ar post
                  (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                    br.state blk.statements ac),
                evalSymEnumArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post with
          | some it_br, some restArms =>
            some ((br.disc, fun fieldVals env =>
              match bindSymPairsTyped? ctx br.fields fieldVals env.vals with
              | some Γ_br => it_br (env.withVals (fun _ => Γ_br))
              | none => Aeneas.ITree.ub "enum field mismatch") :: restArms)
          | _, _ => none
        else none
      | none => none
    | _, _, _, _ => none
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))
end

def tebRunPre? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω : SymState) (preReorg : List ReorgStep) (preRel : List StateRelStep) : Option SymState :=
  (checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg).bind
    (checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd · preRel)

def tebCheckArmWithJoin? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω_in : SymState) (joinState? armEnd? : Option SymState) (joinRel : List StateRelStep)
    (post : SymPost) (checkArm : SymPost → Bool) : Bool :=
  match joinState?, armEnd? with
  | some Ω_join, some Ω_e =>
    Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω_in Ω_e &&
    checkArm (post.withNormal Ω_e) &&
    match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_e joinRel with
    | some Ω_end => Ω_end.beq Ω_join
    | none => false
  | _, _ => checkArm { post with normal? := none }

def tebRunStraightWithPostRel? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat)
    (Ω₀ : SymState) (s : Statement) (postRel : List StateRelStep) : Option SymState :=
  match dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s with
  | none => none
  | some Ω_mid =>
    if tebStaticLoansMonoB Ω₀ Ω_mid then
      checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_mid postRel
    else none

private theorem tebRunPre?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {dropOracle : DropSpecOracle Eff krate ctx}
    {callOracle : CallSpecOracle Eff krate ctx} {argCount : Nat} {Ω Ω' : SymState}
    {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {tgt : SymEvalTarget ctx} {post : SymPost}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hpre : tebRunPre? krate opaqueAdts ctx.aliasFuel fd Ω preReorg preRel = some Ω')
    (htgt : tgt.isStmtOrStmts = true := by rfl) :
    ∃ xfR xfS,
      extractPreITree? krate opaqueAdts ctx Ω preReorg preRel = some (Ω', xfR, xfS) ∧
      StaticLoansMono Ω Ω' ∧
      ∀ {it}, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω' tgt post it →
        SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post
          (fun env => xfR env >>= fun env₁ => xfS env₁ >>= it) := by
  dsimp only [tebRunPre?] at hpre
  rw [Option.bind_eq_some_iff] at hpre
  rcases hpre with ⟨Ω₁, hr1, hr2⟩
  obtain ⟨xfR, hexR, hm1, hre1⟩ := extractReorgTraceITree?_sound ctx hsglob hr1
  obtain ⟨xfS, hexS, hm2, hre2⟩ := extractStateRelTraceITree?_sound ctx (StaticGlobalSigValid.mono hsglob hm1) hr2
  exact ⟨xfR, xfS, by simp [extractPreITree?, hexR, hexS], hm1.trans hm2,
    fun {_it} hit => .reorgPre hre1 (.stateRelPre hre2 hit htgt) htgt⟩

private theorem tebRunStraightWithPostRel?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
    (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
    {argCount : Nat} {Ω₀ Ω_fin : SymState} {s : Statement} {postRel : List StateRelStep}
    {post₀ : SymPost}
    (hsglob : StaticGlobalSigValid Ω₀ sglob) (halive : SymPostAlive post₀)
    (h : tebRunStraightWithPostRel? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s postRel = some Ω_fin) :
    StaticLoansMono Ω₀ Ω_fin ∧
      ∃ it,
        extractStraightStepITree? krate opaqueAdts ctx dropOracle callOracle spec argCount Ω₀ s postRel = some (Ω_fin, it) ∧
        SymEvalStmt krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀ s (post₀.withNormal Ω_fin) it := by
  dsimp only [tebRunStraightWithPostRel?] at h
  cases hst : dagPrep_checkStraightStep? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s with
  | none => rw [hst] at h; cases h
  | some Ω_mid =>
    rw [hst] at h; dsimp only at h
    obtain ⟨hmono, hrl⟩ := dp_ite_some h
    exact extractStraightStepITree?_sound dropOracle callOracle hdrop hcall hsglob halive hst hmono hrl

private theorem tebCheckArmWithJoin?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω_in : SymState} {ss : List Statement}
    {joinState? armEnd? : Option SymState} {joinRel : List StateRelStep} {post : SymPost}
    {checkArm : SymPost → Bool}
    {extractArm : SymPost → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    (halive : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }))
    (hsglob : StaticGlobalSigValid Ω_in sglob)
    (hchk : tebCheckArmWithJoin? krate opaqueAdts ctx.aliasFuel fd Ω_in joinState? armEnd? joinRel post checkArm = true)
    (harm : ∀ post', SymPostAlive post' → checkArm post' = true →
      ∃ it, extractArm post' = some it ∧
        SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_in (.stmts ss) post' it) :
    ∃ it,
      extractArmWithJoinITree? krate opaqueAdts ctx Ω_in joinState? armEnd? joinRel post extractArm = some it ∧
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_in (.stmts ss)
        (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }) it := by
  dsimp only [tebCheckArmWithJoin?] at hchk
  cases joinState? with
  | none =>
    cases armEnd? <;>
      exact @extractArmWithJoinITree?_sound Eff krate opaqueAdts fd ctx sglob dropOracle callOracle
        argCount Ω_in ss none _ joinRel post checkArm extractArm halive hsglob hchk harm
  | some Ω_join =>
    cases armEnd? with
    | none =>
      exact @extractArmWithJoinITree?_sound Eff krate opaqueAdts fd ctx sglob dropOracle callOracle
        argCount Ω_in ss (some Ω_join) none joinRel post checkArm extractArm halive hsglob hchk harm
    | some Ω_e =>
      exact @extractArmWithJoinITree?_sound Eff krate opaqueAdts fd ctx sglob dropOracle callOracle
        argCount Ω_in ss (some Ω_join) (some Ω_e) joinRel post checkArm extractArm halive hsglob hchk harm

mutual
  private theorem extractPlaceExprAtRangeITree?_to_dagPrep {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
        (Ω' : SymState) (s₁ : SymId)
        (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)),
        extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl = some (sp, Ω', s₁, it) →
        dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl = some (sp, Ω', s₁)
    | 0, _, _, _, _, _, _, _, h => by simp [extractPlaceExprAtRangeITree?] at h
    | n + 1, s₀, Ω, ⟨kind, ty⟩, sp, Ω', s₁, it, h => by
      cases kind with
      | Local x =>
        simp only [extractPlaceExprAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, _⟩; simp [dagPrep_evalPlaceExprAtRange?]
      | Global gid gs =>
        simp only [extractPlaceExprAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, _⟩; simp [dagPrep_evalPlaceExprAtRange?]
      | Projection base elem =>
        cases elem with
        | Deref | Field _ _ | PtrMetadata =>
          simp only [extractPlaceExprAtRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨sp₀, Ω₀, s₀', it₀⟩, hb, rfl, rfl, rfl, _⟩
          have hb' := extractPlaceExprAtRangeITree?_to_dagPrep ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' it₀ hb
          simp [dagPrep_evalPlaceExprAtRange?, hb']
        | Index op fromEnd =>
          rw [extractPlaceExprAtRangeITree?.eq_def] at h; dsimp only at h
          cases hb : extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) s₀ Ω base with
          | none => rw [hb] at h; cases h
          | some p =>
            rcases p with ⟨sp₀, Ω₁, s_b, itb⟩; rw [hb] at h; dsimp only at h
            cases ho : extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ op with
            | none => rw [ho] at h; cases h
            | some q =>
              rcases q with ⟨v_i, τ_i, Ω₂, s₁', ito⟩; cases τ_i <;> try (rw [ho] at h; cases h)
              rename_i sc; cases sc <;> try (rw [ho] at h; cases h)
              rename_i it'; cases it' <;> try (rw [ho] at h; cases h)
              rename_i u; cases u <;> simp only [ho] at h <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, _⟩
              have hb' := extractPlaceExprAtRangeITree?_to_dagPrep ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b itb hb
              have ho' := extractOperandAtRangeITree?_to_dagPrep ctx n s_b Ω₁ op v_i _ Ω₂ s₁' ito ho
              rw [dagPrep_evalPlaceExprAtRange?.eq_def]; simp only [hb', ho']; rfl
        | Subslice fOp tOp fromEnd =>
          rw [extractPlaceExprAtRangeITree?.eq_def] at h; dsimp only at h
          cases hb : extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) s₀ Ω base with
          | none => rw [hb] at h; cases h
          | some p =>
            rcases p with ⟨sp₀, Ω₁, s_b, itb⟩; rw [hb] at h; dsimp only at h
            cases hf : extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ fOp with
            | none => rw [hf] at h; cases h
            | some q1 =>
              rcases q1 with ⟨vf, τf, Ω₂, s_f, itf⟩; cases τf <;> try (rw [hf] at h; cases h)
              rename_i sf; cases sf <;> try (rw [hf] at h; cases h)
              rename_i itf'; cases itf' <;> try (rw [hf] at h; cases h)
              rename_i uf; cases uf <;> simp only [hf] at h <;> try contradiction
              cases ht : extractOperandAtRangeITree? krate opaqueAdts ctx n s_f Ω₂ tOp with
              | none => rw [ht] at h; cases h
              | some q2 =>
                rcases q2 with ⟨vt, τt, Ω₃, s₁', itt⟩; cases τt <;> try (rw [ht] at h; cases h)
                rename_i st; cases st <;> try (rw [ht] at h; cases h)
                rename_i itt'; cases itt' <;> try (rw [ht] at h; cases h)
                rename_i ut; cases ut <;> simp only [ht] at h <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, _⟩
                have hb' := extractPlaceExprAtRangeITree?_to_dagPrep ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b itb hb
                have hf' := extractOperandAtRangeITree?_to_dagPrep ctx n s_b Ω₁ fOp vf _ Ω₂ s_f itf hf
                have ht' := extractOperandAtRangeITree?_to_dagPrep ctx n s_f Ω₂ tOp vt _ Ω₃ s₁' itt ht
                rw [dagPrep_evalPlaceExprAtRange?.eq_def]; simp only [hb', hf', ht']; rfl
        | Offset _ _ => simp [extractPlaceExprAtRangeITree?] at h

  private theorem extractOperandAtRangeITree?_to_dagPrep {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy)
        (Ω' : SymState) (s₁ : SymId)
        (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)),
        extractOperandAtRangeITree? krate opaqueAdts ctx n s₀ Ω op = some (v, ⟨τ, Ω', s₁, it⟩) →
        dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω op = some (v, τ, Ω', s₁)
    | _, s₀, Ω, .Const c, _, _, _, _, _, h => by
      rcases c with ⟨kd, ty⟩; cases kd with
      | Bool _ | Char _ =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [extractOperandAtRangeITree?, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h <;> try contradiction
          rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq; simp [dagPrep_evalOperandAtRange?]
        | _ => simp [extractOperandAtRangeITree?] at h
      | FnDef _ =>
        simp only [extractOperandAtRangeITree?, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq; simp [dagPrep_evalOperandAtRange?]
      | Integer iv =>
        rcases iv with ⟨ity, ival⟩
        cases ity with
        | Unsigned u =>
          cases hu : UScalar.ofInt? 64 u ival <;> simp [extractOperandAtRangeITree?, hu] at h
          rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq
          simp [dagPrep_evalOperandAtRange?, hu]
        | Signed i =>
          cases hi : IScalar.ofInt? 64 i ival <;> simp [extractOperandAtRangeITree?, hi] at h
          rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq
          simp [dagPrep_evalOperandAtRange?, hi]
      | Adt var? args =>
        cases var? <;> cases args <;> simp only [extractOperandAtRangeITree?, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h <;> try contradiction
        rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq; simp [dagPrep_evalOperandAtRange?]
      | _ => simp [extractOperandAtRangeITree?] at h
    | n, s₀, Ω, .Copy pl, v, τ, Ω', s₁, it, h => by
      rw [extractOperandAtRangeITree?.eq_def] at h; dsimp only at h
      cases hp : extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl, itp⟩; rw [hp] at h; dsimp only at h
        obtain ⟨hbnd, h⟩ := dp_ite_none_some h
        cases hres : resolvePlaceRead? Ω_pl sp 16 with
        | none => rw [hres] at h; cases h
        | some t =>
          rw [hres] at h; dsimp only at h; obtain ⟨ht, h⟩ := dp_ite_none_some h
          cases hrd : t.read? Ω_pl <;> cases hty : placeSymTy? krate ctx.aliasFuel pl <;>
            rw [hrd, hty] at h <;> try contradiction
          dsimp only at h; obtain ⟨hcond, h⟩ := dp_ite_some h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Sigma.mk.injEq] at h
          rcases h with ⟨⟨v_c, ns, n'⟩, href, rfl, hτ, heq⟩; cases hτ; cases heq
          have hp' := extractPlaceExprAtRangeITree?_to_dagPrep ctx n s₀ Ω pl sp _ s_pl itp hp
          simp only [dagPrep_evalOperandAtRange?, hp', hbnd, Bool.false_eq_true, ↓reduceIte,
            hres, ht, hrd, hty, hcond, href, Option.map_some]
    | n, s₀, Ω, .Move pl, v, τ, Ω', s₁, it, h => by
      rw [extractOperandAtRangeITree?.eq_def] at h; dsimp only at h
      cases hp : extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl, itp⟩; rw [hp] at h; dsimp only at h
        obtain ⟨hbnd, h⟩ := dp_ite_none_some h
        cases hres : resolvePlace? Ω_pl sp 16 with
        | none => rw [hres] at h; cases h
        | some hl =>
          rw [hres] at h; dsimp only at h; obtain ⟨hal, h⟩ := dp_ite_none_some h
          cases hrd : hl.read? Ω_pl <;> cases hty : placeSymTy? krate ctx.aliasFuel pl <;>
            rw [hrd, hty] at h <;> try contradiction
          dsimp only at h; obtain ⟨hcond, h⟩ := dp_ite_some h
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Sigma.mk.injEq] at h
          rcases h with ⟨Ωw, hw, rfl, hτ, heq⟩; cases hτ; cases heq
          have hp' := extractPlaceExprAtRangeITree?_to_dagPrep ctx n s₀ Ω pl sp _ s₁ itp hp
          rw [dagPrep_evalOperandAtRange?.eq_def]; dsimp only
          rw [hp']; dsimp only
          simp only [hbnd, Bool.false_eq_true, ↓reduceIte, hres, hal, hrd, hty, hcond, hw, Option.map_some]
end

private theorem tebCheckShallowBoxDrop?_staticLoansMono {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω₃ : SymState}
    {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : Call} (uw : Block)
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hsh : tebCheckShallowBoxDrop? krate opaqueAdts ctx.aliasFuel Ω tmpPl bPl destPl c = some Ω₃) :
    StaticLoansMono Ω Ω₃ := by
  obtain ⟨_, _, _, _, hm, _⟩ := extractShallowBoxDropITree?_sound (argCount := 0)
    (post := { normal? := some Ω₃, ret? := none, brk := fun _ => none, cont := fun _ => none })
    (rest := []) (uw := uw)
    { isNoopDrop := fun _ _ => true, dropItree := fun _ _ _ => pure () }
    (fun _ => none) hsglob hsh (fun _ => .nil rfl)
  exact hm

private theorem tebSwitchBoolTry_eq_none {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (Ω₀ : SymState) (data : SwitchData) (branches : List Block)
    (f_arm : (Ω₁ : SymState) → (blk : Block) →
      sizeOf blk.statements < 1 + sizeOf data + sizeOf branches →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))
    (htbNone : ∀ b Ω₁ blk,
      dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee =
        some (.bool b, .scalar .Bool, Ω₁) →
      branches[switchTargetIdx data.branches data.fallback fun c =>
        match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false]? = some blk → False) :
    (match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
     | some (.bool b, ⟨.scalar .Bool, Ω₁, it_s⟩) =>
       let idx := switchTargetIdx data.branches data.fallback fun c =>
         match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false
       match hget : branches[idx]? with
       | some blk =>
         have hlt : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hget
         (f_arm Ω₁ blk hlt).map fun it_br env => do let p ← it_s env; it_br p.fst
       | none => none
     | _ => none) = none := by
  cases hex : extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
  | none => rfl
  | some p =>
    rcases p with ⟨v_op, τ_op, Ω_op, it_op⟩
    have hex' := hex
    simp only [extractOperandITree?, extractOperandRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq,
      Sigma.mk.injEq] at hex'
    rcases hex' with ⟨⟨v', τ', Ω', s₁, it'⟩, hexr, rfl, hτ, heq⟩
    cases hτ; cases heq
    have hdp_r := extractOperandAtRangeITree?_to_dagPrep ctx 16 Ω₀.freshSym Ω₀ data.scrutinee v' τ' Ω' s₁ it' hexr
    have hdp : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee = some (v', τ', Ω') := by
      simp [dagPrep_evalOperand?, dagPrep_evalOperandRange?, hdp_r]
    cases v' <;> cases τ' <;> try rfl
    rename_i b sc; cases sc <;> try rfl
    dsimp only
    split
    · rename_i blk hget; exact False.elim (htbNone b Ω' blk hdp hget)
    · rfl

private theorem tebEvalReturn_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ : SymState} {ss' : List Statement} {c : SymStmtCert} {cs : List SymStmtCert}
    {post : SymPost} {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (halive : SymPostAlive post) (hs0 : StaticGlobalSigValid Ω₀ sglob)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω (tebPreReorgOf c) (tebPreRelOf c) = some (Ω₀, xfR, xfS))
    (wrapPre : ∀ {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀ (.stmts (.Return :: ss')) post it →
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmts (.Return :: ss')) post
        (fun env => xfR env >>= fun env₁ => xfS env₁ >>= it))
    (hpre' :
      (if !cs.isEmpty then false
       else match c with
       | .plain _ _ postRel =>
         match Ω₀.getLocal? 0, post.ret? with
         | some (.live v_ret), some Ω_end =>
           v_ret.isOwnedReturned &&
           match checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω₀ postRel with
           | some Ω' => Ω'.beq Ω_end
           | none => false
         | _, _ => false
       | .retPrep _ _ prepFuel =>
         match initRes?, post.ret? with
         | some initRes, some Ω_end =>
           match prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
           | some prepRes =>
             prepRes.endState.beq Ω_end &&
             (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₀ prepRes.reorgTrace with
              | some m => m.beq prepRes.midState | none => false) &&
             (match prepRes.midState.getLocal? 0 with
              | some (.live v_ret) => v_ret.isOwnedReturned | _ => false) &&
             (match checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd prepRes.midState prepRes.stateRelTrace with
              | some e => e.beq prepRes.endState | none => false)
           | none => false
         | _, _ => false
       | _ => false) = true) :
    ∃ it,
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
        Ω (.Return :: ss') (c :: cs) post = some it ∧
      SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.Return :: ss') post it := by
  cases hcsE : cs.isEmpty with
  | false => simp [hcsE] at hpre'
  | true =>
    simp only [hcsE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpre'
    cases c with
    | plain p1 p2 postRel =>
      cases h0 : Ω₀.getLocal? 0 with
      | none => simp [h0] at hpre'
      | some sl =>
        cases sl with
        | dead _ => simp [h0] at hpre'
        | live v_ret =>
          cases hrp : post.ret? with
          | none => simp [h0, hrp] at hpre'
          | some Ω_end =>
            simp only [h0, hrp, Bool.and_eq_true] at hpre'
            cases hrel : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω₀ postRel with
            | none => simp [hrel] at hpre'
            | some Ω' =>
              simp only [hrel] at hpre'
              have heq := SymState.beq_sound hpre'.2; subst heq
              obtain ⟨xf, hexRel, _, hxf⟩ := extractStateRelTraceITree?_sound ctx hs0 hrel
              have hevRet : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀
                  (.Return :: ss') post (tebWrapPostWeaken ctx (fun | .ret => xf | _ => fun env => pure env)
                    (fun env => pure (.ret env))) :=
                .consDiverge (.postWeaken
                  (xf := fun | .ret => xf | _ => fun env => pure env)
                  (.«return» h0 hpre'.1 (rfl : ({ post with normal? := none, ret? := some Ω₀ }.get .ret) = some Ω₀))
                  (fun o Ω₁ ho => by
                    cases o with
                    | cont_normal => simp [SymPost.get] at ho
                    | ret => simp only [SymPost.get] at ho; cases ho; exact ⟨Ω', hrp, hxf⟩
                    | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.brk d) _ ho)⟩
                    | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.cont_loop d) _ ho)⟩))
              refine ⟨_, ?_, wrapPre hevRet⟩
              rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
              simp only [hcsE, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, hrp, hpre'.1, hexRel, hpre'.2]
    | retPrep p1 p2 prepFuel =>
      cases initRes? with
      | none => simp at hpre'
      | some initRes =>
        cases hrp : post.ret? with
        | none => simp [hrp] at hpre'
        | some Ω_end =>
          simp only [hrp] at hpre'
          cases hpr : prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel (fdLocalSymTyHint? krate ctx.aliasFuel fd) with
          | none => simp [hpr] at hpre'
          | some prepRes =>
            simp only [hpr, Bool.and_eq_true] at hpre'
            rcases hpre' with ⟨⟨⟨hbe, hre⟩, hloc⟩, hsr⟩
            have heEnd := SymState.beq_sound hbe; subst heEnd
            cases hrr : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₀ prepRes.reorgTrace with
            | none => simp [hrr] at hre
            | some m' =>
              simp only [hrr] at hre
              have heM := SymState.beq_sound hre; subst heM
              cases hl0 : prepRes.midState.getLocal? 0 with
              | none => simp [hl0] at hloc
              | some sl =>
                cases sl with
                | dead _ => simp [hl0] at hloc
                | live v_ret =>
                  simp only [hl0] at hloc
                  cases hsrt : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd prepRes.midState prepRes.stateRelTrace with
                  | none => simp [hsrt] at hsr
                  | some e' =>
                    simp only [hsrt] at hsr
                    have heE := SymState.beq_sound hsr; subst heE
                    obtain ⟨xfR2, hexR2, hmR, hxfR⟩ := extractReorgTraceITree?_sound ctx hs0 hrr
                    obtain ⟨xfS2, hexS2, _, hxfS⟩ := extractStateRelTraceITree?_sound ctx (StaticGlobalSigValid.mono hs0 hmR) hsrt
                    have hevRet : SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀
                        (.Return :: ss') post (fun env => xfR2 env >>=
                          (tebWrapPostWeaken ctx (fun | .ret => xfS2 | _ => fun env => pure env)
                            (fun env => pure (.ret env)))) :=
                      .reorgPre hxfR (.consDiverge (.postWeaken
                        (xf := fun | .ret => xfS2 | _ => fun env => pure env)
                        (.«return» hl0 hloc (rfl : ({ post with normal? := none, ret? := some prepRes.midState }.get .ret) = some prepRes.midState))
                        (fun o Ω₁ ho => by
                          cases o with
                          | cont_normal => simp [SymPost.get] at ho
                          | ret => simp only [SymPost.get] at ho; cases ho; exact ⟨prepRes.endState, hrp, hxfS⟩
                          | brk d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.brk d) _ ho)⟩
                          | cont_loop d => exact ⟨Ω₁, ho, .nil Ω₁ (halive (.cont_loop d) _ ho)⟩)))
                    refine ⟨_, ?_, wrapPre hevRet⟩
                    rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                    simp only [hcsE, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpr, hrp, hbe,
                      hexR2, hre, hl0, hloc, hexS2]
    | _ => simp at hpre'

private theorem tebEvalSwitchConcreteBool_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ Ω₁ : SymState} {data : SwitchData} {branches : List Block} {ss' : List Statement}
    {p1 : List ReorgStep} {p2 : List StateRelStep}
    {armCerts : List SymStmtCert} {armEnd? joinState? : Option SymState} {joinRel : List StateRelStep}
    {cs : List SymStmtCert} {post : SymPost} {b : Bool} {blk : Block}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (halive : SymPostAlive post) (hs0 : StaticGlobalSigValid Ω₀ sglob)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω p1 p2 = some (Ω₀, xfR, xfS))
    (wrapPre : ∀ {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀ (.stmts (.Switch data branches :: ss')) post it →
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmts (.Switch data branches :: ss')) post
        (fun env => xfR env >>= fun env₁ => xfS env₁ >>= it))
    (hcCont : (match joinState? with
      | some Ω_j =>
        Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
        checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs post
      | none => cs.isEmpty) = true)
    (ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee = some (.bool b, .scalar .Bool, Ω₁))
    (hg : branches[switchTargetIdx data.branches data.fallback fun c =>
      match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false]? = some blk)
    (hArm : tebCheckArmWithJoin? krate opaqueAdts ctx.aliasFuel fd Ω₁ joinState? armEnd? joinRel post
      (checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts) = true)
    (harm : ∀ (post' : SymPost), StaticGlobalSigValid Ω₁ sglob → SymPostAlive post' →
      checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts post' = true →
      ∃ it, evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₁ blk.statements armCerts post' = some it ∧
        SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ blk.statements post' it)
    (hcont : ∀ (Ω_j : SymState), StaticGlobalSigValid Ω_j sglob →
      checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs post = true →
      ∃ it, evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω_j ss' cs post = some it ∧
        SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_j ss' post it) :
    ∃ it,
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
        Ω (.Switch data branches :: ss')
        (.switchConcrete p1 p2 armCerts armEnd? joinState? joinRel :: cs) post = some it ∧
      SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.Switch data branches :: ss') post it := by
  have halJ : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }) := by
    cases joinState? with
    | none => exact halive.clearNormal
    | some Ω_j =>
      simp only [Bool.and_eq_true] at hcCont
      exact halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
  obtain ⟨it_s, hexS, hm1, hevS⟩ := extractOperandITree?_sound ctx hs0 ho
  have hs1 := StaticGlobalSigValid.mono hs0 hm1
  obtain ⟨it_br, hexBr, hbr⟩ := @tebCheckArmWithJoin?_sound Eff krate opaqueAdts fd ctx sglob dropOracle
    callOracle argCount Ω₁ blk.statements joinState? armEnd? joinRel post _ _ (by cases joinState? <;> exact halJ) hs1 hArm (harm · hs1)
  have hevSw : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀
      (.stmt (.Switch data branches))
      (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none })
      (fun env => do let (env₁, _) ← it_s env; it_br env₁) :=
    .switchConcreteBool hevS rfl hg (by cases joinState? <;> exact hbr)
  cases joinState? with
  | none =>
    refine ⟨_, ?_, wrapPre (.consDiverge hevSw)⟩
    rw [evalSymStmtsITree?.eq_def]; dsimp only [tebPreReorgOf, tebPreRelOf]; rw [hexPre]; dsimp only
    simp only [hexS]
    split
    · rename_i it_sw htb2
      split at htb2
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some, Option.orElse_some, Option.some.injEq] at htb2
        subst htb2; simp only [hcCont, ↓reduceIte]
      · rename_i hg₁; cases (hg.symm.trans hg₁)
    · rename_i htb2
      split at htb2
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some, Option.orElse_some] at htb2; cases htb2
      · rename_i hg₁; cases (hg.symm.trans hg₁)
  | some Ω_j =>
    simp only [Bool.and_eq_true] at hcCont
    obtain ⟨it_ss, hexSS, hss⟩ := hcont Ω_j
      (StaticGlobalSigValid.mono hs0 (tebStaticLoansMonoB_sound hcCont.1.2)) hcCont.2
    refine ⟨_, ?_, wrapPre (.cons hevSw hss)⟩
    rw [evalSymStmtsITree?.eq_def]; dsimp only [tebPreReorgOf, tebPreRelOf]; rw [hexPre]; dsimp only
    simp only [hexS]
    split
    · rename_i it_sw htb2
      split at htb2
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some, Option.orElse_some, Option.some.injEq] at htb2
        subst htb2
        simp only [hcCont.1.1, hcCont.1.2, Bool.and_self, ↓reduceIte, hexSS, Option.map_some]; rfl
      · rename_i hg₁; cases (hg.symm.trans hg₁)
    · rename_i htb2
      split at htb2
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some, Option.orElse_some] at htb2; cases htb2
      · rename_i hg₁; cases (hg.symm.trans hg₁)

private theorem tebEvalSwitchConcreteEnum_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ Ω₁ : SymState} {data : SwitchData} {branches : List Block} {ss' : List Statement}
    {p1 : List ReorgStep} {p2 : List StateRelStep}
    {armCerts : List SymStmtCert} {armEnd? joinState? : Option SymState} {joinRel : List StateRelStep}
    {cs : List SymStmtCert} {post : SymPost}
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {t : SymReadTarget} {v_raw : SymVal} {adtTy : SymTy}
    {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal} {blk : Block}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (halive : SymPostAlive post) (hs0 : StaticGlobalSigValid Ω₀ sglob)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω p1 p2 = some (Ω₀, xfR, xfS))
    (wrapPre : ∀ {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀ (.stmts (.Switch data branches :: ss')) post it →
      SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmts (.Switch data branches :: ss')) post
        (fun env => xfR env >>= fun env₁ => xfS env₁ >>= it))
    (hcCont : (match joinState? with
      | some Ω_j =>
        Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
        checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs post
      | none => cs.isEmpty) = true)
    (htbNone : ∀ b Ω₁ blk,
      dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee =
        some (.bool b, .scalar .Bool, Ω₁) →
      branches[switchTargetIdx data.branches data.fallback fun c =>
        match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false]? = some blk → False)
    (hscr : data.scrutinee = .Copy pl)
    (hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl = some (sp, Ω₁))
    (hb : dagPrep_checkPlaceBounds Ω₁ sp = true)
    (hrr : resolvePlaceRead? Ω₁ sp 16 = some t)
    (ht : t.isHoleTarget = true)
    (hrd : t.read? Ω₁ = some v_raw)
    (hpt : placeSymTy? krate ctx.aliasFuel pl = some adtTy)
    (hs : v_raw.stripLoans = .variant tyId vid disc fs)
    (htym : valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy = true)
    (hg : branches[switchTargetIdx data.branches data.fallback fun c =>
      match constExprMatchInt? krate c with | some n => n == disc | none => false]? = some blk)
    (hArm : tebCheckArmWithJoin? krate opaqueAdts ctx.aliasFuel fd Ω₁ joinState? armEnd? joinRel post
      (checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts) = true)
    (harm : ∀ (post' : SymPost), StaticGlobalSigValid Ω₁ sglob → SymPostAlive post' →
      checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts post' = true →
      ∃ it, evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₁ blk.statements armCerts post' = some it ∧
        SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ blk.statements post' it)
    (hcont : ∀ (Ω_j : SymState), StaticGlobalSigValid Ω_j sglob →
      checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs post = true →
      ∃ it, evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω_j ss' cs post = some it ∧
        SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω_j ss' post it) :
    ∃ it,
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
        Ω (.Switch data branches :: ss')
        (.switchConcrete p1 p2 armCerts armEnd? joinState? joinRel :: cs) post = some it ∧
      SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.Switch data branches :: ss') post it := by
  have halJ : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }) := by
    cases joinState? with
    | none => exact halive.clearNormal
    | some Ω_j =>
      simp only [Bool.and_eq_true] at hcCont
      exact halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
  obtain ⟨it_pl, hexPl, hm1, hevPl⟩ := extractPlaceExprITree?_sound ctx hs0 hp
  have hs1 := StaticGlobalSigValid.mono hs0 hm1
  obtain ⟨it_br, hexBr, hbr⟩ := @tebCheckArmWithJoin?_sound Eff krate opaqueAdts fd ctx sglob dropOracle
    callOracle argCount Ω₁ blk.statements joinState? armEnd? joinRel post _ _ (by cases joinState? <;> exact halJ) hs1 hArm (harm · hs1)
  have hevSw : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀
      (.stmt (.Switch data branches))
      (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none })
      (fun env => do let env₁ ← it_pl env; it_br env₁) :=
    .switchEnumConcrete hscr hevPl (dagPrep_checkPlaceBounds_sound hb)
      (resolvePlaceRead?_sound hrr) (.hole ht hrd hs (semValMatchesErasedTy_of_valMatches htym)) hg (by cases joinState? <;> exact hbr)
  have htryNone := tebSwitchBoolTry_eq_none ctx Ω₀ data branches
    (fun Ω_t blk_t _ =>
      extractArmWithJoinITree? krate opaqueAdts ctx Ω_t joinState? armEnd? joinRel post
        (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω_t blk_t.statements armCerts))
    htbNone
  cases joinState? with
  | none =>
    refine ⟨_, ?_, wrapPre (.consDiverge hevSw)⟩
    rw [evalSymStmtsITree?.eq_def]; dsimp only [tebPreReorgOf, tebPreRelOf]; rw [hexPre]; dsimp only
    rw [htryNone]
    simp only [Option.orElse_none, hscr, hexPl, hb, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hrr, ht, hrd, hpt, hs, htym]
    split
    · rename_i it_sw hte
      split at hte
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some, Option.some.injEq] at hte
        subst hte; simp only [hcCont, ↓reduceIte]
      · rename_i hg₁; cases (hg.symm.trans hg₁)
    · rename_i hte
      split at hte
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some] at hte; cases hte
      · rename_i hg₁; cases (hg.symm.trans hg₁)
  | some Ω_j =>
    simp only [Bool.and_eq_true] at hcCont
    obtain ⟨it_ss, hexSS, hss⟩ := hcont Ω_j
      (StaticGlobalSigValid.mono hs0 (tebStaticLoansMonoB_sound hcCont.1.2)) hcCont.2
    refine ⟨_, ?_, wrapPre (.cons hevSw hss)⟩
    rw [evalSymStmtsITree?.eq_def]; dsimp only [tebPreReorgOf, tebPreRelOf]; rw [hexPre]; dsimp only
    rw [htryNone]
    simp only [Option.orElse_none, hscr, hexPl, hb, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hrr, ht, hrd, hpt, hs, htym]
    split
    · rename_i it_sw hte
      split at hte
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some, Option.some.injEq] at hte
        subst hte
        simp only [hcCont.1.1, hcCont.1.2, Bool.and_self, ↓reduceIte, hexSS, Option.map_some]; rfl
      · rename_i hg₁; cases (hg.symm.trans hg₁)
    · rename_i hte
      split at hte
      · rename_i blk₁ hg₁
        have heqB : blk = blk₁ := Option.some.inj (hg.symm.trans hg₁)
        subst heqB
        simp only [hexBr, Option.map_some] at hte; cases hte
      · rename_i hg₁; cases (hg.symm.trans hg₁)

mutual
  /-- Completeness of `evalSymStmtsITree?` wrt `checkSymStmts?`: extracts the exact `ITree` and `SymEvalStmtsCharon`. -/
  theorem evalSymStmtsITree?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (Ω : SymState) (ss : List Statement) (certs : List SymStmtCert) (post : SymPost)
      (hsglob : StaticGlobalSigValid Ω sglob) (halive : SymPostAlive post)
      (h : checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω ss certs post = true) :
      ∃ it,
        evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω ss certs post = some it ∧
        SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω ss post it := by
    cases hss : ss with
    | nil =>
      rw [hss] at h
      cases certs with
      | cons _ _ => simp [checkSymStmts?] at h
      | nil =>
        simp only [checkSymStmts?] at h
        cases hnorm : post.normal? with
        | none => simp [hnorm] at h
        | some Ω_tgt =>
          simp only [hnorm] at h
          have heq := SymState.beq_sound h; subst heq
          exact ⟨_, by simp [evalSymStmtsITree?, hnorm, h], .nil hnorm⟩
    | cons s ss' =>
      have hss_lt : sizeOf ss' < sizeOf ss := by rw [hss]; simp +arith
      rw [hss] at h
      cases certs with
      | nil => simp [checkSymStmts?] at h
      | cons c cs =>
        rw [checkSymStmts?.eq_def] at h; dsimp only at h
        split at h
        · cases h
        · rename_i Ω₀ hpre_dp
          have hpre : tebRunPre? krate opaqueAdts ctx.aliasFuel fd Ω (tebPreReorgOf c) (tebPreRelOf c) = some Ω₀ := by
            cases c <;> exact hpre_dp
          have hpre' := h
          obtain ⟨xfR, xfS, hexPre, hm0, wrapPre⟩ := tebRunPre?_sound (tgt := .stmts (s :: ss')) (post := post) hsglob hpre
          have hs0 := StaticGlobalSigValid.mono hsglob hm0
          have doStraight : ∀ postRel,
              (match tebRunStraightWithPostRel? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s postRel with
               | none => false
               | some Ω_fin => checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_fin ss' cs post) = true →
              ∃ Ω_fin it_s it_ss,
                extractStraightStepITree? krate opaqueAdts ctx dropOracle callOracle spec argCount Ω₀ s postRel = some (Ω_fin, it_s) ∧
                evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_fin ss' cs post = some it_ss ∧
                SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₀ (s :: ss') post
                  (fun env => do
                    match ← it_s env with
                    | .normal env' => it_ss env'
                    | .brk d env' => pure (.brk d env')
                    | .contLoop d env' => pure (.contLoop d env')
                    | .ret env' => pure (.ret env')) := fun postRel hst => by
            cases hfin : tebRunStraightWithPostRel? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s postRel with
            | none => rw [hfin] at hst; cases hst
            | some Ω_fin =>
              rw [hfin] at hst
              obtain ⟨hmF, it_s, hexS, hs_eval⟩ := tebRunStraightWithPostRel?_sound dropOracle callOracle hdrop hcall
                (post₀ := post) hs0 halive hfin
              obtain ⟨it_ss, hexSS, hss_eval⟩ := evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall
                Ω_fin ss' cs post (StaticGlobalSigValid.mono hs0 hmF) halive hst
              exact ⟨Ω_fin, it_s, it_ss, hexS, hexSS, .cons hs_eval hss_eval⟩
          cases s with
          | Assign tmpPl rv =>
            cases c with
            | shallowBoxDrop p1 p2 =>
              cases rv <;> try (dsimp only at hpre'; cases hpre'; done)
              rename_i bPl bk
              cases bk <;> try (dsimp only at hpre'; cases hpre'; done)
              cases ss' with
              | nil => dsimp only at hpre'; cases hpre'
              | cons s₂ rest =>
                have hrest_lt : sizeOf rest < sizeOf ss := by rw [hss]; simp +arith
                cases s₂ <;> try (dsimp only at hpre'; cases hpre'; done)
                rename_i cCall destPl uw
                dsimp only at hpre'
                split at hpre'
                · cases hpre'
                · rename_i Ω₃ hsh_dp
                  have hsh : tebCheckShallowBoxDrop? krate opaqueAdts ctx.aliasFuel Ω₀ tmpPl bPl destPl cCall = some Ω₃ := hsh_dp
                  have hm3 := tebCheckShallowBoxDrop?_staticLoansMono ctx uw hs0 hsh
                  obtain ⟨it_rest, hexRest, hss_eval⟩ := evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall
                    Ω₃ rest cs post (StaticGlobalSigValid.mono hs0 hm3) halive hpre'
                  obtain ⟨it_b, it_tmp, it_dest, hexSh, _, hevSh⟩ :=
                    extractShallowBoxDropITree?_sound dropOracle callOracle hs0 hsh (fun _ => hss_eval)
                  refine ⟨_, ?_, wrapPre hevSh⟩
                  rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                  rw [hexSh]; simp only [hexRest, Option.map_some]
            | plain p1 p2 postRel =>
              dsimp only at hpre'
              obtain ⟨Ω_fin, it_s, it_ss, hexS, hexSS, hevS⟩ := doStraight postRel hpre'
              refine ⟨_, ?_, wrapPre hevS⟩
              rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
              rw [hexS]; simp only [hexSS, Option.map_some]
            | _ => cases hpre'
          | SetDiscriminant _ _ | StorageLive _ | StorageDead _
          | PlaceMention _ | Drop _ _ _ _ | Assert _ _ | Call _ _ _ | Nop =>
            cases c with
            | plain p1 p2 postRel =>
              dsimp only at hpre'
              obtain ⟨Ω_fin, it_s, it_ss, hexS, hexSS, hevS⟩ := doStraight postRel hpre'
              refine ⟨_, ?_, wrapPre hevS⟩
              rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
              rw [hexS]; simp only [hexSS, Option.map_some]
            | _ => cases hpre'
          | Return =>
            dsimp only at hpre'
            exact tebEvalReturn_sound dropOracle callOracle halive hs0 hexPre
              (fun hit => wrapPre hit) (by cases c <;> exact hpre')
          | Break d =>
            dsimp only at hpre'
            cases c with
            | plain p1 p2 postRel =>
              cases postRel with
              | cons _ _ => cases hpre'
              | nil =>
                cases hb : post.brk d with
                | none => simp [hb] at hpre'
                | some Ω_b =>
                  simp only [hb] at hpre'
                  have heq := SymState.beq_sound hpre'; subst heq
                  refine ⟨_, ?_, wrapPre (.consDiverge (.«break» d hb))⟩
                  rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                  simp only [hb, hpre', ↓reduceIte]
            | _ => cases hpre'
          | Continue d =>
            dsimp only at hpre'
            cases c with
            | plain p1 p2 postRel =>
              cases postRel with
              | cons _ _ => cases hpre'
              | nil =>
                cases hc : post.cont d with
                | none => simp [hc] at hpre'
                | some Ω_c =>
                  simp only [hc] at hpre'
                  have heq := SymState.beq_sound hpre'; subst heq
                  refine ⟨_, ?_, wrapPre (.consDiverge (.«continue» d hc))⟩
                  rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                  simp only [hc, hpre', ↓reduceIte]
            | _ => cases hpre'
          | Panic _ _ | UnwindTerminate _ | UnwindResume | UndefinedBehavior | Unsupported _ =>
            dsimp only at hpre'
            cases c with
            | plain p1 p2 postRel =>
              cases postRel with
              | cons _ _ => cases hpre'
              | nil =>
                refine ⟨_, ?_, wrapPre (.consDiverge (by first
                  | exact .panicStmt | exact .unwindTerminate _ | exact .unwindResume
                  | exact .undefinedBehavior | exact .unsupported _ rfl))⟩
                rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]
            | _ => cases hpre'
          | Switch data branches =>
            have hsw_sz : 1 + sizeOf data + sizeOf branches < sizeOf ss := by rw [hss]; simp +arith
            let postOfJ : Option SymState → SymPost := fun
              | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }
            have mkFinishSw : ∀ (joinState? : Option SymState)
                (it_sw : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))),
                (match joinState? with
                 | some Ω_j =>
                   Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
                   checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs post
                 | none => cs.isEmpty) = true →
                SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
                  Ω₀ (.stmt (.Switch data branches)) (postOfJ joinState?) it_sw →
                ∃ it,
                  (match joinState? with
                   | some Ω_j =>
                     if Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j then
                       (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                         Ω_j ss' cs post).map fun it_ss =>
                         (fun env => xfR env >>= fun env₁ => xfS env₁ >>= fun env => do
                           match ← it_sw env with
                           | .normal env' => it_ss env'
                           | .brk d env' => pure (.brk d env')
                           | .contLoop d env' => pure (.contLoop d env')
                           | .ret env' => pure (.ret env'))
                     else none
                   | none =>
                     if cs.isEmpty then
                       some (fun env => xfR env >>= fun env₁ => xfS env₁ >>= it_sw)
                     else none) = some it ∧
                  SymEvalStmtsCharon krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.Switch data branches :: ss') post it := by
              intro joinState? it_sw hcCont hsw
              cases joinState? with
              | none =>
                simp only [hcCont, ↓reduceIte]
                exact ⟨_, rfl, wrapPre (.consDiverge hsw)⟩
              | some Ω_j =>
                simp only [Bool.and_eq_true] at hcCont
                obtain ⟨it_ss, hexSS, hss⟩ := evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall
                  Ω_j ss' cs post (StaticGlobalSigValid.mono hs0 (tebStaticLoansMonoB_sound hcCont.1.2)) halive hcCont.2
                refine ⟨_, ?_, wrapPre (.cons hsw hss)⟩
                simp only [hcCont.1.1, hcCont.1.2, Bool.and_self, ↓reduceIte, hexSS, Option.map_some]; rfl
            have mkHalJ : ∀ (joinState? : Option SymState),
                (match joinState? with
                 | some Ω_j =>
                   Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
                   checkSymStmts? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs post
                 | none => cs.isEmpty) = true →
                SymPostAlive (postOfJ joinState?) := fun joinState? hcCont => by
              cases joinState? with
              | none => exact halive.clearNormal
              | some Ω_j =>
                simp only [Bool.and_eq_true] at hcCont
                exact halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
            cases c with
            | switchConcrete p1 p2 armCerts armEnd? joinState? joinRel =>
              dsimp only at hpre'
              simp only [Bool.and_eq_true] at hpre'
              rcases hpre' with ⟨hcCont_dp, hArm⟩
              split at hArm
              · rename_i bB heqTB; subst hArm
                cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
                | none => rw [ho] at heqTB; cases heqTB
                | some p =>
                  rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at heqTB
                  cases vs <;> cases τs <;> try cases heqTB
                  rename_i b sc; cases sc <;> try cases heqTB
                  dsimp only at heqTB
                  split at heqTB
                  · rename_i blk hg
                    simp only [Option.some.injEq] at heqTB
                    have hlt : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hg
                    have : sizeOf blk.statements < sizeOf ss := Nat.lt_trans hlt hsw_sz
                    exact tebEvalSwitchConcreteBool_sound dropOracle callOracle halive hs0 hexPre
                      (fun hit => wrapPre hit) (by cases joinState? <;> exact hcCont_dp) ho hg heqTB
                      (fun post' hs1 halArm hcArm =>
                        evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω₁ blk.statements armCerts post' hs1 halArm hcArm)
                      (fun Ω_j hsj hcj =>
                        evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω_j ss' cs post hsj halive hcj)
                  · cases heqTB
              · rename_i htbNone
                have htbN : ∀ b Ω₁ blk,
                    dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee =
                      some (.bool b, .scalar .Bool, Ω₁) →
                    branches[switchTargetIdx data.branches data.fallback fun c =>
                      match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false]? = some blk → False := by
                  intro b Ω₁ blk ho hg; rw [ho] at htbNone; dsimp only at htbNone
                  split at htbNone
                  · cases htbNone
                  · rename_i hget; cases (hg.symm.trans hget)
                cases hscr : data.scrutinee with
                | Const _ | Move _ => simp [hscr] at hArm
                | Copy pl =>
                  simp only [hscr] at hArm
                  cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
                  | none => simp [hp] at hArm
                  | some p =>
                    rcases p with ⟨sp, Ω₁⟩; simp only [hp] at hArm
                    cases hb : dagPrep_checkPlaceBounds Ω₁ sp with
                    | false => simp [hb] at hArm
                    | true =>
                      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hArm
                      cases hrr : resolvePlaceRead? Ω₁ sp 16 with
                      | none => simp [hrr] at hArm
                      | some t =>
                        simp only [hrr] at hArm
                        cases ht : t.isHoleTarget with
                        | false => simp [ht] at hArm
                        | true =>
                          simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hArm
                          cases hrd : t.read? Ω₁ with
                          | none => simp [hrd] at hArm
                          | some v_raw =>
                            cases hpt : placeSymTy? krate ctx.aliasFuel pl with
                            | none => simp [hrd, hpt] at hArm
                            | some adtTy =>
                              simp only [hrd, hpt] at hArm
                              cases hs : v_raw.stripLoans with
                              | variant tyId vid disc fs =>
                                simp only [hs] at hArm
                                cases htym : valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy with
                                | false => simp [htym] at hArm
                                | true =>
                                  simp only [htym, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hArm
                                  split at hArm
                                  · rename_i blk hg
                                    have hlt : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hg
                                    have : sizeOf blk.statements < sizeOf ss := Nat.lt_trans hlt hsw_sz
                                    exact tebEvalSwitchConcreteEnum_sound dropOracle callOracle halive hs0 hexPre
                                      (fun hit => wrapPre hit) (by cases joinState? <;> exact hcCont_dp) htbN hscr hp hb hrr ht hrd hpt hs htym hg hArm
                                      (fun post' hs1 halArm hcArm =>
                                        evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω₁ blk.statements armCerts post' hs1 halArm hcArm)
                                      (fun Ω_j hsj hcj =>
                                        evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω_j ss' cs post hsj halive hcj)
                                  · cases hArm
                              | _ => simp [hs] at hArm
            | switchSym _ _ tCerts fCerts tEnd? fEnd? joinState? tRel fRel =>
              dsimp only at hpre'
              cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
              | none => rw [ho] at hpre'; cases hpre'
              | some p =>
                rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at hpre'
                cases vs with
                | sym σ_s tyv =>
                  cases τs with
                  | scalar sc =>
                    cases tyv with
                    | scalar scv =>
                      cases scv <;> cases sc <;> try (simp only at hpre'; cases hpre'; done)
                      dsimp only at hpre'
                      split at hpre'
                      · rename_i blkT blkF hT hF
                        simp only [Bool.and_eq_true] at hpre'
                        rcases hpre' with ⟨⟨hcCont, hcT⟩, hcF⟩
                        have : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hT
                        have : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hF
                        have halJ := mkHalJ joinState? hcCont
                        obtain ⟨it_s, hexS, hm1, hevS⟩ := extractOperandITree?_sound ctx hs0 ho
                        have hs1 := StaticGlobalSigValid.mono hs0 hm1
                        obtain ⟨itT, hexT, hitT⟩ := tebCheckArmWithJoin?_sound (ss := blkT.statements) halJ hs1 hcT
                          fun post' hal' h' =>
                            evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω₁ blkT.statements tCerts post' hs1 hal' h'
                        obtain ⟨itF, hexF, hitF⟩ := tebCheckArmWithJoin?_sound (ss := blkF.statements) halJ hs1 hcF
                          fun post' hal' h' =>
                            evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω₁ blkF.statements fCerts post' hs1 hal' h'
                        obtain ⟨it, hexFin, hevFin⟩ := mkFinishSw joinState?
                          (fun env => do let (env₁, a_b) ← it_s env; let b : Bool := cast ctx.carrier_bool a_b; if b then itT env₁ else itF env₁)
                          hcCont (.switchSymBool hevS hT hF (by cases joinState? <;> exact hitT) (by cases joinState? <;> exact hitF))
                        refine ⟨it, ?_, hevFin⟩
                        rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                        simp only [hexS]
                        split
                        · rename_i blkT₁ blkF₁ hT₁ hF₁
                          have heqT : blkT = blkT₁ := Option.some.inj (hT.symm.trans hT₁)
                          have heqF : blkF = blkF₁ := Option.some.inj (hF.symm.trans hF₁)
                          subst heqT; subst heqF
                          simp only [hexT, hexF]
                          cases joinState? <;> (dsimp only at hexFin ⊢; exact hexFin)
                        · rename_i hTF
                          exfalso; exact hTF blkT blkF hT hF
                      · cases hpre'
                    | _ => simp only at hpre'; cases hpre'
                  | _ => simp only at hpre'; cases hpre'
                | _ => simp only at hpre'; cases hpre'
            | switchInt _ _ armCerts defCerts armEnds? defEnd? joinState? armRels defRel =>
              dsimp only at hpre'
              cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
              | none => rw [ho] at hpre'; cases hpre'
              | some p =>
                rcases p with ⟨vs, τs, Ω₁⟩; cases τs <;> try (rw [ho] at hpre'; cases hpre')
                rename_i sc; cases sc <;> try (rw [ho] at hpre'; cases hpre')
                rename_i ity
                rw [ho] at hpre'; dsimp only at hpre'
                cases hD : branches[data.fallback]? with
                | none => rw [hD] at hpre'; cases hpre'
                | some blkD =>
                  rw [hD] at hpre'; dsimp only at hpre'
                  simp only [Bool.and_eq_true] at hpre'
                  rcases hpre' with ⟨⟨hcCont, hcArms⟩, hcD⟩
                  have : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hD
                  have : sizeOf branches < 1 + sizeOf data + sizeOf branches := by omega
                  have halJ := mkHalJ joinState? hcCont
                  obtain ⟨it_s, hexS, hm1, hevS⟩ := extractOperandITree?_sound ctx hs0 ho
                  have hs1 := StaticGlobalSigValid.mono hs0 hm1
                  obtain ⟨it_arms, hexArms, it_ign, harms⟩ := evalSymIntArmsITree?_sound dropOracle callOracle hdrop hcall
                    Ω₁ data.branches branches armCerts armEnds? joinState? armRels post hs1 halJ hcArms
                  obtain ⟨itD, hexD, hitD⟩ := tebCheckArmWithJoin?_sound (ss := blkD.statements) halJ hs1 hcD
                    fun post' hal' h' =>
                      evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω₁ blkD.statements defCerts post' hs1 hal' h'
                  obtain ⟨it, hexFin, hevFin⟩ := mkFinishSw joinState? _ hcCont (.switchInt hevS harms hD (by cases joinState? <;> exact hitD))
                  refine ⟨it, ?_, hevFin⟩
                  rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                  simp only [hexS]
                  split
                  · rename_i blkD₁ hD₁
                    have heqD : blkD = blkD₁ := Option.some.inj (hD.symm.trans hD₁)
                    subst heqD
                    simp only [hexArms, hexD]
                    cases joinState? <;> (dsimp only at hexFin ⊢; exact hexFin)
                  · rename_i hD₁
                    cases (hD.symm.trans hD₁)
            | switchEnumSym _ _ armCerts armEnds? joinState? armRels =>
              dsimp only at hpre'
              cases hscr : data.scrutinee with
              | Const _ | Move _ => rw [hscr] at hpre'; cases hpre'
              | Copy pl =>
                rw [hscr] at hpre'; dsimp only at hpre'
                cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
                | none => rw [hp] at hpre'; cases hpre'
                | some p =>
                  rcases p with ⟨sp, Ω₁⟩; rw [hp] at hpre'; dsimp only at hpre'
                  cases hb : dagPrep_checkPlaceBounds Ω₁ sp with
                  | false => simp [hb] at hpre'
                  | true =>
                    simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpre'
                    cases hres : resolvePlace? Ω₁ sp 16 with
                  | none => rw [hres] at hpre'; cases hpre'
                  | some h_scrut =>
                    rw [hres] at hpre'; dsimp only at hpre'
                    cases hrd : h_scrut.read? Ω₁ with
                    | none => rw [hrd] at hpre'; cases hpre'
                    | some vs =>
                      cases vs with
                      | sym σ tyA | symB σ tyA =>
                        cases tyA with
                        | adt tyId rs ts cs_adt trs =>
                          rw [hrd] at hpre'; dsimp only at hpre'
                          cases hexp : expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                          | none => rw [hexp] at hpre'; cases hpre'
                          | some enumBranches =>
                            rw [hexp] at hpre'; simp only [Bool.and_eq_true] at hpre'
                            rcases hpre' with ⟨hcCont, hcArms⟩
                            have : sizeOf branches < 1 + sizeOf data + sizeOf branches := by omega
                            have halJ := mkHalJ joinState? hcCont
                            obtain ⟨it_pl, hexPl, hm1, hevPl⟩ := extractPlaceExprITree?_sound ctx hs0 hp
                            have hs1 := StaticGlobalSigValid.mono hs0 hm1
                            obtain ⟨it_arms, hexArms, it_ign, harms⟩ := evalSymEnumArmsITree?_sound dropOracle callOracle hdrop hcall
                              Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post hs1 halJ hcArms
                            have hreadOr : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs_adt trs)) ∨
                                h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs_adt trs)) := by
                              first | exact .inl hrd | exact .inr hrd
                            obtain ⟨it, hexFin, hevFin⟩ := mkFinishSw joinState? _ hcCont
                              (.switchEnumSym hscr hevPl (dagPrep_checkPlaceBounds_sound hb)
                                (resolvePlace?_sound hres) hreadOr (expandSymEnum?_sound hexp) harms)
                            refine ⟨it, ?_, hevFin⟩
                            rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                            simp only [hscr, hexPl, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hrd, hexp, hexArms]
                            cases joinState? <;> (dsimp only at hexFin ⊢; simp only [hrd] at hexFin; exact hexFin)
                        | _ => rw [hrd] at hpre'; cases hpre'
                      | _ => rw [hrd] at hpre'; cases hpre'
            | _ => cases hpre'
          | Loop body =>
            have hlp_sz : 1 + sizeOf body < sizeOf ss := by rw [hss]; simp +arith
            dsimp only at hpre'
            cases c with
            | loop _ _ invState initRel bodyCerts brk0Join? =>
              dsimp only at hpre'
              simp only [Bool.and_eq_true] at hpre'
              rcases hpre' with ⟨⟨hcInit, hcCont⟩, hcBody⟩
              cases hrl : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω₀ initRel with
              | none => rw [hrl] at hcInit; cases hcInit
              | some Ω_i =>
                rw [hrl] at hcInit
                have heqI := SymState.beq_sound hcInit; subst heqI
                have : sizeOf body.statements < 1 + sizeOf body := teb_sizeOf_loop_lt_stmt body
                obtain ⟨xfI, hexI, hmI, hxfI⟩ := extractStateRelTraceITree?_sound ctx hs0 hrl
                have hsI := StaticGlobalSigValid.mono hs0 hmI
                have halI := hxfI.to_stateRel.2
                cases brk0Join? with
                | none =>
                  have halLoop := halive.clearNormal.enterLoop halI
                  obtain ⟨it_b, hexB, hbody⟩ := evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall
                    Ω_i body.statements bodyCerts ({ post with normal? := none }.enterLoop Ω_i) hsI halLoop hcBody
                  refine ⟨_, ?_, wrapPre (.consDiverge (.loop hxfI hbody))⟩
                  rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                  simp only [hexI, hcInit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hexB, hcCont]; rfl
                | some Ω_a =>
                  simp only [Bool.and_eq_true] at hcCont
                  have hmonoA : tebStaticLoansMonoB Ω₀ Ω_a = true := hcCont.1.2
                  have halA := halive.withNormal (SymState.checkBoxDerefPtrsAlive_sound hcCont.1.1)
                  have halLoop := halA.enterLoop halI
                  obtain ⟨it_b, hexB, hbody⟩ := evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall
                    Ω_i body.statements bodyCerts ((post.withNormal Ω_a).enterLoop Ω_i) hsI halLoop hcBody
                  obtain ⟨it_ss, hexSS, hss⟩ := evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall
                    Ω_a ss' cs post (StaticGlobalSigValid.mono hs0 (tebStaticLoansMonoB_sound hmonoA)) halive hcCont.2
                  refine ⟨_, ?_, wrapPre (.cons (.loop hxfI hbody) hss)⟩
                  rw [evalSymStmtsITree?.eq_def]; dsimp only; rw [hexPre]; dsimp only
                  simp only [hexI, hcInit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hexB,
                    hcCont.1.1, hmonoA, Bool.and_self, hexSS, Option.map_some]; rfl
            | _ => cases hpre'
  termination_by (sizeOf ss, 0)
  decreasing_by
    all_goals (simp_wf; exact Prod.Lex.left _ _ (by omega))

  theorem evalSymIntArmsITree?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (Ω₁ : SymState) (rem : List (ConstExpr × Nat)) (allBranches : List Block)
      (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      (hsglob : StaticGlobalSigValid Ω₁ sglob)
      (halive : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }))
      (h : checkSymIntArms? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
        Ω₁ rem allBranches armCerts armEnds? joinState? armRels post = true) :
      ∃ it_arms,
        evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₁ rem allBranches armCerts armEnds? joinState? armRels post = some it_arms ∧
        ∃ it_ign, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
          (.intArms rem allBranches it_arms)
          (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none })
          it_ign := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at h
      cases armCerts <;> cases armEnds? <;> cases armRels <;> simp [checkSymIntArms?] at h
      exact ⟨[], by simp [evalSymIntArmsITree?.eq_def], _, .intArmsNil⟩
    | cons hd rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at h
      rcases hd with ⟨c, brIdx⟩
      cases armCerts with
      | nil => simp [checkSymIntArms?] at h
      | cons ac acs =>
        cases armEnds? with
        | nil => simp [checkSymIntArms?] at h
        | cons ae aes =>
          cases armRels with
          | nil => simp [checkSymIntArms?] at h
          | cons ar ars =>
            rw [checkSymIntArms?.eq_def] at h; dsimp only at h
            cases hk : constExprMatchInt? krate c with
            | none => rw [hk] at h; cases h
            | some k =>
              cases hblk : allBranches[brIdx]? with
              | none => rw [hk, hblk] at h; cases h
              | some blk =>
                rw [hk, hblk] at h
                simp only [Bool.and_eq_true] at h
                have : sizeOf blk.statements < sizeOf allBranches := by
                  have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
                obtain ⟨it_k, hexK, hit_k⟩ := tebCheckArmWithJoin?_sound (ss := blk.statements) halive hsglob h.1
                  fun post' hal' hc' =>
                    evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall Ω₁ blk.statements ac post' hsglob hal' hc'
                obtain ⟨it_arms, hexRest, it_ign, hrest⟩ := evalSymIntArmsITree?_sound dropOracle callOracle hdrop hcall
                  Ω₁ rest allBranches acs aes joinState? ars post hsglob halive h.2
                refine ⟨(k, it_k) :: it_arms, ?_, _, .intArmsCons hk hblk (by cases joinState? <;> exact hit_k) hrest⟩
                rw [evalSymIntArmsITree?.eq_def]; dsimp only; rw [hk]
                split
                · rename_i k₁ blk₁ hk₁ hblk₁
                  have hkEq : k = k₁ := Option.some.inj hk₁
                  have heqB : blk = blk₁ := Option.some.inj (hblk.symm.trans hblk₁)
                  subst hkEq; subst heqB
                  simp only [hexRest]; rw [hexK]
                · rename_i hnone
                  exact False.elim (hnone k blk rfl hblk)
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))

  theorem evalSymEnumArmsITree?_sound {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
      {sglob : StaticGlobalSig Eff krate fd ctx} {spec : SymOracleSpec}
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (Ω₁ : SymState) (rem : List ExpandEnumBranch) (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List Block) (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      (hsglob : StaticGlobalSigValid Ω₁ sglob)
      (halive : SymPostAlive (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none }))
      (h : checkSymEnumArms? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
        Ω₁ rem dataBranches fallback allBranches armCerts armEnds? joinState? armRels post = true) :
      ∃ it_arms,
        evalSymEnumArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₁ rem dataBranches fallback allBranches armCerts armEnds? joinState? armRels post = some it_arms ∧
        ∃ it_ign, SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
          (.enumArms rem dataBranches fallback allBranches it_arms)
          (match joinState? with | some Ω_j => post.withNormal Ω_j | none => { post with normal? := none })
          it_ign := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at h
      cases armCerts <;> cases armEnds? <;> cases armRels <;> simp [checkSymEnumArms?] at h
      exact ⟨[], by simp [evalSymEnumArmsITree?.eq_def], _, .enumArmsNil dataBranches fallback allBranches⟩
    | cons br rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at h
      cases armCerts with
      | nil => simp [checkSymEnumArms?] at h
      | cons ac acs =>
        cases armEnds? with
        | nil => simp [checkSymEnumArms?] at h
        | cons ae aes =>
          cases armRels with
          | nil => simp [checkSymEnumArms?] at h
          | cons ar ars =>
            rw [checkSymEnumArms?.eq_def] at h; dsimp only at h
            split at h
            · rename_i blk hblk
              simp only [Bool.and_eq_true] at h
              have : sizeOf blk.statements < sizeOf allBranches := by
                have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
              have hmonoBr : tebStaticLoansMonoB Ω₁ br.state = true := h.1.1
              have hsbr := StaticGlobalSigValid.mono hsglob (tebStaticLoansMonoB_sound hmonoBr)
              obtain ⟨it_br, hexBr, hit_br⟩ := tebCheckArmWithJoin?_sound (ss := blk.statements) halive hsbr h.1.2
                fun post' hal' hc' =>
                  evalSymStmtsITree?_sound dropOracle callOracle hdrop hcall br.state blk.statements ac post' hsbr hal' hc'
              obtain ⟨it_arms, hexRest, it_ign, hrest⟩ := evalSymEnumArmsITree?_sound dropOracle callOracle hdrop hcall
                Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post hsglob halive h.2
              refine ⟨_, ?_, _, .enumArmsCons hblk (by cases joinState? <;> exact hit_br) hrest⟩
              rw [evalSymEnumArmsITree?.eq_def]; dsimp only
              split
              · rename_i blk₁ hblk₁
                have heqB : blk = blk₁ := Option.some.inj (hblk.symm.trans hblk₁)
                subst heqB
                simp only [hmonoBr, ↓reduceIte, hexRest]; rw [hexBr]; rfl
              · rename_i hblk₁
                cases (hblk.symm.trans hblk₁)
            · cases h
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))
end

end BodyITreeExtractor

end Aeneas.Elab
