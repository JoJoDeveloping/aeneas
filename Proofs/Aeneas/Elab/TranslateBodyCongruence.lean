import Proofs.Aeneas.Elab.TranslateBodyCongruenceCore

/-!
# Body Evaluation `ITreeRel` Congruence, Final Return Congruence, & `DropGlue` Agreement (`M75`)

Companion module atop `Proofs.Aeneas.Elab.TranslateBodyCongruenceCore` (`≤ 2,000` LoC):

- `tebCheckSymStmtsCompat?_to_checkSymStmts?`
- `extractArmWithJoinITree?_congr`
- Mutual `evalSymStmtsITree?_congr`, `evalSymIntArmsITree?_congr`, `evalSymEnumArmsITree?_congr`
- `evalFinalRetAndBacks_congr` and `tebDropGlueInit_agrees`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
open MiniRust.LLBC
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

/-! ## Section 3: Body Evaluation Congruence, Final Extraction Congruence, & `DropGlue` Agreement -/

section BodyEvalCongruence

private theorem tebExpandEnumAbsEntries_hasTypedSym (σ : SymId) (adtTy : SymTy)
    (fields : List (SymId × SymTy)) (s : SymId) (t : SymTy) :
    ∀ (es : List AbsProjEntry) {e' : AbsProjEntry},
      e' ∈ expandEnumAbsEntries σ adtTy fields es →
      tebEntryHasTypedSym s t e' = true →
      (∃ e ∈ es, tebEntryHasTypedSym s t e = true) ∨ (s, t) ∈ fields
  | [], e', hm, _ => by cases hm
  | e :: rest, e', hm, he' => by
    cases e with
    | loanShr _ _ | borrowMut _ _ | loanMut _ _ | borrowShr _ _ =>
      simp only [expandEnumAbsEntries, List.mem_cons] at hm
      rcases hm with rfl | htl
      · exact .inl ⟨_, .head _, he'⟩
      · rcases tebExpandEnumAbsEntries_hasTypedSym σ adtTy fields s t rest htl he' with ⟨e₀, hm₀, he₀⟩ | hf
        · exact .inl ⟨e₀, .tail _ hm₀, he₀⟩
        · exact .inr hf
    | projLoans σ' ty R =>
      rw [expandEnumAbsEntries] at hm; dsimp only at hm
      split at hm
      · rcases List.mem_append.mp hm with hf | htl
        · rw [List.mem_filterMap] at hf; rcases hf with ⟨⟨σ_f, ty_f⟩, hmem, hmk⟩
          split at hmk <;> try contradiction
          simp only [Option.some.injEq] at hmk; subst hmk
          simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at he'
          rw [← he'.1, ← he'.2]; exact .inr hmem
        · rcases tebExpandEnumAbsEntries_hasTypedSym σ adtTy fields s t rest htl he' with ⟨e₀, hm₀, he₀⟩ | hf
          · exact .inl ⟨e₀, .tail _ hm₀, he₀⟩
          · exact .inr hf
      · rcases List.mem_cons.mp hm with rfl | htl
        · exact .inl ⟨_, .head _, he'⟩
        · rcases tebExpandEnumAbsEntries_hasTypedSym σ adtTy fields s t rest htl he' with ⟨e₀, hm₀, he₀⟩ | hf
          · exact .inl ⟨e₀, .tail _ hm₀, he₀⟩
          · exact .inr hf
    | projBorrows σ' ty R =>
      rw [expandEnumAbsEntries] at hm; dsimp only at hm
      split at hm
      · rcases List.mem_append.mp hm with hf | htl
        · rw [List.mem_filterMap] at hf; rcases hf with ⟨⟨σ_f, ty_f⟩, _, hmk⟩
          split at hmk <;> try contradiction
          simp only [Option.some.injEq] at hmk; subst hmk; cases he'
        · rcases tebExpandEnumAbsEntries_hasTypedSym σ adtTy fields s t rest htl he' with ⟨e₀, hm₀, he₀⟩ | hf
          · exact .inl ⟨e₀, .tail _ hm₀, he₀⟩
          · exact .inr hf
      · rcases List.mem_cons.mp hm with rfl | htl
        · cases he'
        · rcases tebExpandEnumAbsEntries_hasTypedSym σ adtTy fields s t rest htl he' with ⟨e₀, hm₀, he₀⟩ | hf
          · exact .inl ⟨e₀, .tail _ hm₀, he₀⟩
          · exact .inr hf
    | symProj σ' ty R isLoan =>
      rw [expandEnumAbsEntries] at hm; dsimp only at hm
      split at hm
      · rcases List.mem_append.mp hm with hf | htl
        · rw [List.mem_filterMap] at hf; rcases hf with ⟨⟨σ_f, ty_f⟩, _, hmk⟩
          split at hmk <;> try contradiction
          simp only [Option.some.injEq] at hmk; subst hmk; cases he'
        · rcases tebExpandEnumAbsEntries_hasTypedSym σ adtTy fields s t rest htl he' with ⟨e₀, hm₀, he₀⟩ | hf
          · exact .inl ⟨e₀, .tail _ hm₀, he₀⟩
          · exact .inr hf
      · rcases List.mem_cons.mp hm with rfl | htl
        · cases he'
        · rcases tebExpandEnumAbsEntries_hasTypedSym σ adtTy fields s t rest htl he' with ⟨e₀, hm₀, he₀⟩ | hf
          · exact .inl ⟨e₀, .tail _ hm₀, he₀⟩
          · exact .inr hf

private theorem tebExpandSymEnum?_hasTypedSym {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₁ : SymState} {h_scrut : SymHole} {tyId : TypeDeclId} {enumBranches : List ExpandEnumBranch}
    (hexp : expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId = some enumBranches)
    {br : ExpandEnumBranch} (hbr : br ∈ enumBranches) {s : SymId} {t : SymTy}
    (ht : tebStateHasTypedSym br.state s t = true) :
    tebStateHasTypedSym Ω₁ s t = true ∨ (s, t) ∈ br.fields := by
  have doRep : ∀ {vid : VariantId} {disc : Int} {Ω_mid : SymState},
      (SymLoanTarget.symHole h_scrut).replaceWithVal? Ω₁
        (.variant tyId vid disc (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = some Ω_mid →
      tebStateHasTypedSym Ω_mid s t = true → tebStateHasTypedSym Ω₁ s t = true ∨ (s, t) ∈ br.fields := by
    intro vid disc Ω_mid hw hm
    rcases tebSymHole_write?_hasTypedSym hw hm with h0 | hv
    · exact .inl h0
    · right
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
        List.mem_map] at hv
      obtain ⟨w, ⟨⟨σ_f, ty_f⟩, hmf, rfl⟩, hwT⟩ := hv
      obtain ⟨rfl, rfl⟩ := tebVal_mkSym_hasTypedSym σ_f s ty_f t hwT
      exact hmf
  have hgetEx : ∃ (i : Nat), ∃ (hi : i < enumBranches.length), enumBranches[i]? = some br := by
    rcases List.mem_iff_getElem.mp hbr with ⟨i, hi, rfl⟩
    exact ⟨i, hi, List.getElem?_eq_getElem hi⟩
  rcases hgetEx with ⟨i, hi, hget⟩
  have hes := expandSymEnum?_sound hexp
  cases hes with
  | expandSym _ _ _ _ _ _ _ _ hlen hbrs =>
    have hi' : i < _ := hlen ▸ hi
    obtain ⟨_, _, _, _, _, _, _, hw⟩ := hbrs i hi' br hget
    exact doRep hw ht
  | expandSymB _ _ _ _ _ _ _ _ hlen hbrs =>
    have hi' : i < _ := hlen ▸ hi
    obtain ⟨_, _, _, _, _, _, Ω_mid, hw, hst⟩ := hbrs i hi' br hget
    rw [hst] at ht
    simp only [expandEnumAbs, tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true, List.mem_map] at ht
    have hmid : tebStateHasTypedSym Ω_mid s t = true ∨ (s, t) ∈ br.fields := by
      rcases ht with (hloc | han) | ⟨A', ⟨A, hAm, rfl⟩, e', he', he'T⟩
      · left; simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inl (.inl hloc)
      · left; simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inl (.inr han)
      · rcases tebExpandEnumAbsEntries_hasTypedSym _ _ br.fields s t
            A.entries he' he'T with ⟨e₀, hm₀, he₀⟩ | hf
        · left; simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨A, hAm, e₀, hm₀, he₀⟩
        · exact .inr hf
    rcases hmid with hm | hf
    · exact doRep hw hm
    · exact .inr hf

private theorem tebCheckArmCompat?_to_checkArm {krate : Crate} {opaqueAdts : List TypeDeclId}
    {aliasFuel : Nat} {Ω_in : SymState} {joinState? armEnd? : Option SymState}
    {joinRel : List StateRelStep} {post : SymPost}
    {compatArm checkArm : SymPost → Bool}
    (harm : ∀ post', compatArm post' = true → checkArm post' = true)
    (h : tebCheckArmCompat? krate opaqueAdts aliasFuel Ω_in joinState? armEnd? joinRel post compatArm = true) :
    tebCheckArmWithJoin? krate opaqueAdts aliasFuel Ω_in joinState? armEnd? joinRel post checkArm = true := by
  dsimp only [tebCheckArmCompat?] at h
  dsimp only [tebCheckArmWithJoin?]
  cases joinState? with
  | none => exact harm _ h
  | some Ω_join =>
    cases armEnd? with
    | none => exact harm _ h
    | some Ω_e =>
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨⟨⟨hal, hmono⟩, hc⟩, _⟩, hrel⟩
      exact ⟨⟨⟨hal, hmono⟩, harm _ hc⟩, hrel⟩

private theorem teb_bind_assoc3 {E : Effect.{0}} {α β γ δ : Type}
    (t₁ : ITree E α) (f : α → ITree E β) (g : β → ITree E γ) (h : γ → ITree E δ) :
    (do let a ← t₁; let b ← f a; let c ← g b; h c) =
      ((do let a ← t₁; let b ← f a; g b) >>= h) := by
  simp only [_root_.LawfulMonad.bind_assoc]

mutual
  theorem tebCheckSymStmtsCompat?_to_checkSymStmts? {krate : Crate} {opaqueAdts : List TypeDeclId}
      {aliasFuel : Nat} {fd : FunDecl} {spec : SymOracleSpec} {argCount : Nat}
      {initRes? : Option InitSymResult} (Ω : SymState) (ss : List Statement) (cs : List SymStmtCert)
      (post : SymPost)
      (h : tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω ss cs post = true) :
      checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω ss cs post = true := by
    cases hss : ss with
    | nil =>
      rw [hss] at h
      cases cs with
      | cons _ _ => simp [tebCheckSymStmtsCompat?] at h
      | nil =>
        rw [checkSymStmts?.eq_def]
        rw [tebCheckSymStmtsCompat?.eq_def] at h
        exact h
    | cons s ss' =>
      have hss_lt : sizeOf ss' < sizeOf ss := by rw [hss]; simp +arith
      rw [hss] at h
      cases cs with
      | nil => simp [tebCheckSymStmtsCompat?] at h
      | cons c cs' =>
        rw [tebCheckSymStmtsCompat?.eq_def] at h; dsimp only at h
        cases hre : checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω (tebPreReorgOf c) with
        | none => simp [tebCheckPreRelAgree?, hre] at h
        | some Ω₁ =>
          simp only [tebCheckPreRelAgree?, hre] at h
          cases hag : tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω₁ (tebPreRelOf c) with
          | false => simp [hag] at h
          | true =>
            simp only [hag, ↓reduceIte] at h
            cases hrl : checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω₁ (tebPreRelOf c) with
            | none => rw [hrl] at h; cases h
            | some Ω₀ =>
              rw [hrl] at h; dsimp only at h
              have hpre_dp : tebRunPre? krate opaqueAdts aliasFuel Ω (tebPreReorgOf c) (tebPreRelOf c) = some Ω₀ := by
                simp [tebRunPre?, hre, hrl]
              rw [checkSymStmts?.eq_def]; dsimp only
              split
              · rename_i hnone
                exfalso
                have hnone' : tebRunPre? krate opaqueAdts aliasFuel Ω (tebPreReorgOf c) (tebPreRelOf c) = none := by
                  cases c <;> exact hnone
                cases (hnone'.symm.trans hpre_dp)
              · rename_i Ω₀' hsome
                have hsome' : tebRunPre? krate opaqueAdts aliasFuel Ω (tebPreReorgOf c) (tebPreRelOf c) = some Ω₀' := by
                  cases c <;> exact hsome
                have hΩeq : Ω₀ = Ω₀' := Option.some.inj (hpre_dp.symm.trans hsome')
                subst hΩeq
                have doStraightCheck : ∀ (st : Statement) (postRel : List StateRelStep) {Ω_mid Ω_fin : SymState},
                    dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ st = some Ω_mid →
                    tebStaticLoansMonoB Ω₀ Ω_mid = true →
                    checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω_mid postRel = some Ω_fin →
                    tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_fin ss' cs' post = true →
                    (match tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ st postRel with
                     | none => false
                     | some Ω_fin' => checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_fin' ss' cs' post) = true := by
                  intro st postRel Ω_mid Ω_fin hst hmono hrl2 hrest
                  have hstr : tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ st postRel = some Ω_fin := by
                    simp [tebRunStraightWithPostRel?, hmono, hrl2, hst]
                  rw [hstr]
                  exact tebCheckSymStmtsCompat?_to_checkSymStmts? Ω_fin ss' cs' post hrest
                cases s with
                | Assign tmpPl rv =>
                  cases c with
                  | shallowBoxDrop _ _ =>
                    cases rv <;> try (dsimp only at h; cases h; done)
                    rename_i bPl bk; cases bk <;> try (dsimp only at h; cases h; done)
                    cases ss' <;> try (dsimp only at h; cases h; done)
                    rename_i s₂ rest; cases s₂ <;> try (dsimp only at h; cases h; done)
                    rename_i cCall destPl uw; dsimp only at h
                    have hrest_lt : sizeOf rest < sizeOf ss := by rw [hss]; simp +arith
                    cases hsh : tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall with
                    | none => rw [hsh] at h; cases h
                    | some Ω₃ =>
                      rw [hsh] at h
                      change (match tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall with
                        | none => false
                        | some Ω₃ => checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₃ rest cs' post) = true
                      rw [hsh]
                      exact tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₃ rest cs' post h
                  | plain _ _ postRel =>
                    dsimp only at h
                    cases hst : dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ (.Assign tmpPl rv) with
                    | none => rw [hst] at h; cases h
                    | some Ω_mid =>
                      rw [hst] at h; simp only [Bool.and_eq_true] at h
                      cases hrl2 : checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω_mid postRel with
                      | none => rw [hrl2] at h; simp at h
                      | some Ω_fin =>
                        rw [hrl2] at h
                        exact doStraightCheck (.Assign tmpPl rv) postRel hst h.1.1 hrl2 h.2
                  | _ => cases h
                | SetDiscriminant _ _ | StorageLive _ | StorageDead _
                | PlaceMention _ | Drop _ _ _ _ | Assert _ _ | Call _ _ _ | Nop =>
                  simp only [Bool.and_eq_true] at h; rcases h with ⟨_, h⟩
                  cases c with
                  | plain _ _ postRel =>
                    dsimp only at h
                    cases hst : dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ _ with
                    | none => rw [hst] at h; cases h
                    | some Ω_mid =>
                      rw [hst] at h; simp only [Bool.and_eq_true] at h
                      cases hrl2 : checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω_mid postRel with
                      | none => rw [hrl2] at h; simp at h
                      | some Ω_fin =>
                        rw [hrl2] at h
                        exact doStraightCheck _ postRel hst h.1.1 hrl2 h.2
                  | _ => cases h
                | Return =>
                  dsimp only at h ⊢
                  cases hcs : cs'.isEmpty with
                  | false => simp [hcs] at h
                  | true =>
                    simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases c with
                    | plain preReorg preRel postRel =>
                      simp only [Bool.and_eq_true] at h
                      have hchk := h.2
                      rw [checkSymStmts?.eq_def] at hchk; dsimp only at hchk
                      split at hchk
                      · cases hchk
                      · rename_i Ω₀'' hsome2
                        have hsome2' : tebRunPre? krate opaqueAdts aliasFuel Ω (tebPreReorgOf (.plain preReorg preRel postRel)) (tebPreRelOf (.plain preReorg preRel postRel)) = some Ω₀'' := hsome2
                        have heq2 : Ω₀ = Ω₀'' := Option.some.inj (hpre_dp.symm.trans hsome2')
                        subst heq2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk ⊢; exact hchk
                    | retPrep preReorg preRel prepFuel =>
                      cases hinitR : initRes? with
                      | none => simp [hinitR] at h
                      | some initRes =>
                        cases hrp : post.ret? with
                        | none => simp [hinitR, hrp] at h
                        | some Ω_end =>
                          simp only [hinitR, hrp] at h
                          cases hpr : prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel with
                          | none => rw [hpr] at h; simp at h
                          | some prepRes =>
                            rw [hpr] at h; simp only [Bool.and_eq_true] at h
                            have hchk := h.2
                            rw [checkSymStmts?.eq_def] at hchk; dsimp only at hchk
                            split at hchk
                            · cases hchk
                            · rename_i Ω₀'' hsome2
                              have hsome2' : tebRunPre? krate opaqueAdts aliasFuel Ω (tebPreReorgOf (.retPrep preReorg preRel prepFuel)) (tebPreRelOf (.retPrep preReorg preRel prepFuel)) = some Ω₀'' := hsome2
                              have heq2 : Ω₀ = Ω₀'' := Option.some.inj (hpre_dp.symm.trans hsome2')
                              subst heq2; simp only [List.isEmpty_nil, hrp] at hchk ⊢; exact hchk
                    | _ => cases h
                | Break _ | Continue _ | Panic _ _ | UnwindTerminate _ | UnwindResume
                | UndefinedBehavior | Unsupported _ =>
                  dsimp only at h
                  rw [checkSymStmts?.eq_def] at h; dsimp only at h
                  split at h
                  · cases h
                  · rename_i Ω₀'' hsome2
                    have hsome2' : tebRunPre? krate opaqueAdts aliasFuel Ω (tebPreReorgOf c) (tebPreRelOf c) = some Ω₀'' := by
                      cases c <;> exact hsome2
                    have heq2 : Ω₀ = Ω₀'' := Option.some.inj (hpre_dp.symm.trans hsome2')
                    subst heq2; exact h
                | Switch data branches =>
                  have hsw_lt : 1 + sizeOf data + sizeOf branches < sizeOf ss := by rw [hss]; simp +arith
                  have hCont : ∀ (joinState? : Option SymState),
                      (match joinState? with
                       | some Ω_j =>
                         Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
                         tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss' cs' post
                       | none => cs'.isEmpty) = true →
                      (match joinState? with
                       | some Ω_j =>
                         Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
                         checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss' cs' post
                       | none => cs'.isEmpty) = true := by
                    intro joinState? hc
                    cases joinState? with
                    | none => exact hc
                    | some Ω_j =>
                      simp only [Bool.and_eq_true] at hc ⊢
                      exact ⟨hc.1, tebCheckSymStmtsCompat?_to_checkSymStmts? Ω_j ss' cs' post hc.2⟩
                  cases c with
                  | switchConcrete _ _ armCerts armEnd? joinState? joinRel =>
                    dsimp only at h ⊢
                    have okContC := hCont joinState?
                    split at h
                    · rename_i b htb
                      subst h
                      cases ho : dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
                      | none => rw [ho] at htb; cases htb
                      | some p =>
                        rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at htb
                        cases vs <;> cases τs <;> try cases htb
                        rename_i b_v sc; cases sc <;> try cases htb
                        dsimp only at htb
                        split at htb
                        · rename_i blk hblk
                          simp only [Option.some.injEq] at htb
                          have hlt_b : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hblk
                          have : sizeOf blk.statements < sizeOf ss := Nat.lt_trans hlt_b hsw_lt
                          simp only [Bool.and_eq_true] at htb
                          rw [Bool.and_eq_true]
                          refine ⟨okContC htb.1, ?_⟩
                          dsimp only
                          split
                          · rename_i b' hb'
                            split at hb'
                            · rename_i blk' hblk'
                              have heqB := Option.some.inj (hblk.symm.trans hblk'); subst heqB
                              simp only [Option.some.injEq] at hb'; subst hb'
                              exact tebCheckArmCompat?_to_checkArm
                                (fun p' hp' => tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₁ blk.statements armCerts p' hp') htb.2
                            · cases hb'
                          · rename_i hbNone
                            exfalso
                            split at hbNone
                            · cases hbNone
                            · rename_i hno; cases (hblk.symm.trans hno)
                        · cases htb
                    · rename_i htb
                      have hNotBool : ∀ bv Ω₁' blk',
                          dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee =
                            some (.bool bv, .scalar .Bool, Ω₁') →
                          branches[switchTargetIdx data.branches data.fallback fun c =>
                            match constExprMatchInt? c with | some n => (n != 0) == bv | none => false]? = some blk' → False := by
                        intro bv Ω₁' blk' ho' hg'
                        rw [ho'] at htb; dsimp only at htb; split at htb
                        · cases htb
                        · rename_i hno; cases (hg'.symm.trans hno)
                      cases hscr : data.scrutinee with
                      | Const _ | Move _ => simp [hscr] at h
                      | Copy pl =>
                        simp only [hscr] at h
                        cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
                        | none => simp [hp] at h
                        | some p =>
                          rcases p with ⟨sp, Ω₁⟩; simp only [hp] at h
                          cases hb : dagPrep_checkPlaceBounds Ω₁ sp with
                          | false => simp [hb] at h
                          | true =>
                            simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                            cases hrr : resolvePlaceRead? Ω₁ sp 16 with
                            | none => simp [hrr] at h
                            | some t =>
                              simp only [hrr] at h
                              cases ht : t.isHoleTarget with
                              | false => simp [ht] at h
                              | true =>
                                simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                cases hrd : t.read? Ω₁ with
                                | none => simp [hrd] at h
                                | some v_raw =>
                                  cases hpt : placeSymTy? krate aliasFuel pl with
                                  | none => simp [hrd, hpt] at h
                                  | some adtTy =>
                                    simp only [hrd, hpt] at h
                                    cases hstr : v_raw.stripLoans with
                                    | variant tyId vid disc fs =>
                                      simp only [hstr] at h
                                      cases hmty : valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy with
                                      | false => simp [hmty] at h
                                      | true =>
                                        simp only [hmty, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                        split at h
                                        · rename_i blk hblk
                                          simp only [Bool.and_eq_true] at h
                                          have hlt_b : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hblk
                                          have : sizeOf blk.statements < sizeOf ss := Nat.lt_trans hlt_b hsw_lt
                                          rw [Bool.and_eq_true]
                                          refine ⟨okContC h.1, ?_⟩
                                          dsimp only
                                          split
                                          · rename_i b' hb'
                                            exfalso
                                            cases ho : dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ (.Copy pl) with
                                            | none => simp [ho] at hb'
                                            | some p' =>
                                              rcases p' with ⟨vs, τs, Ω₁'⟩; rw [ho] at hb'
                                              cases vs <;> cases τs <;> try cases hb'
                                              rename_i bv sc; cases sc <;> try cases hb'
                                              dsimp only at hb'; split at hb'
                                              · rename_i blk' hblk'; exact hNotBool bv Ω₁' blk' (by simpa [hscr] using ho) hblk'
                                              · cases hb'
                                          · simp only [hp, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                              hrr, ht, hrd, hpt, hstr, hmty]
                                            split
                                            · rename_i blk' hblk'
                                              have heqB := Option.some.inj (hblk.symm.trans hblk'); subst heqB
                                              exact tebCheckArmCompat?_to_checkArm
                                                (fun p' hp' => tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₁ blk.statements armCerts p' hp') h.2
                                            · rename_i hno; cases (hblk.symm.trans hno)
                                        · cases h
                                    | _ => simp [hstr] at h
                  | switchSym _ _ tCerts fCerts tEnd? fEnd? joinState? tRel fRel =>
                    dsimp only at h ⊢
                    cases ho : dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
                    | none => rw [ho] at h; cases h
                    | some p =>
                      rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at h
                      cases vs with
                      | sym σ_s tyv =>
                        cases τs with
                        | scalar sc =>
                          cases tyv with
                          | scalar scv =>
                            cases scv <;> cases sc <;> try (simp only at h; cases h; done)
                            dsimp only at h
                            split at h
                            · rename_i blkT blkF hT hF
                              simp only [Bool.and_eq_true] at h
                              have hltT : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hT
                              have hltF : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hF
                              have : sizeOf blkT.statements < sizeOf ss := Nat.lt_trans hltT hsw_lt
                              have : sizeOf blkF.statements < sizeOf ss := Nat.lt_trans hltF hsw_lt
                              dsimp only
                              split
                              · rename_i blkT' blkF' hT' hF'
                                have heqT := Option.some.inj (hT.symm.trans hT'); subst heqT
                                have heqF := Option.some.inj (hF.symm.trans hF'); subst heqF
                                simp only [Bool.and_eq_true]
                                exact ⟨⟨hCont joinState? h.1.1,
                                    tebCheckArmCompat?_to_checkArm
                                      (fun p' hp' => tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₁ blkT.statements tCerts p' hp') h.1.2⟩,
                                  tebCheckArmCompat?_to_checkArm
                                    (fun p' hp' => tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₁ blkF.statements fCerts p' hp') h.2⟩
                              · rename_i hbad; exfalso; exact hbad blkT blkF hT hF
                            · cases h
                          | _ => simp only at h; cases h
                        | _ => simp only at h; cases h
                      | _ => simp only at h; cases h
                  | switchInt _ _ armCerts defCerts armEnds? defEnd? joinState? armRels defRel =>
                    dsimp only at h ⊢
                    cases ho : dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
                    | none => rw [ho] at h; cases h
                    | some p =>
                      rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at h
                      cases τs <;> try (simp only at h; cases h; done)
                      rename_i sc; cases sc <;> try (simp only at h; cases h; done)
                      dsimp only at h
                      cases hD : branches[data.fallback]? with
                      | none => rw [hD] at h; cases h
                      | some blkD =>
                        rw [hD] at h; simp only [Bool.and_eq_true] at h
                        have hltD : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hD
                        have : sizeOf blkD.statements < sizeOf ss := Nat.lt_trans hltD hsw_lt
                        have : sizeOf branches < sizeOf ss := by omega
                        dsimp only
                        simp only [Bool.and_eq_true]
                        exact ⟨⟨hCont joinState? h.1.1,
                            tebCheckSymIntArmsCompat?_to_checkSymIntArms?
                              Ω₁ data.branches branches armCerts armEnds? joinState? armRels post h.1.2⟩,
                          tebCheckArmCompat?_to_checkArm
                            (fun p' hp' => tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₁ blkD.statements defCerts p' hp') h.2⟩
                  | switchEnumSym _ _ armCerts armEnds? joinState? armRels =>
                    dsimp only at h ⊢
                    cases hscr : data.scrutinee with
                    | Const _ | Move _ => simp [hscr] at h
                    | Copy pl =>
                      simp only [hscr] at h
                      cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
                      | none => simp [hp] at h
                      | some p =>
                        rcases p with ⟨sp, Ω₁⟩; simp only [hp] at h
                        cases hb : dagPrep_checkPlaceBounds Ω₁ sp with
                        | false => simp [hb] at h
                        | true =>
                          simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                          cases hres : resolvePlace? Ω₁ sp 16 with
                          | none => simp [hres] at h
                          | some h_scrut =>
                            simp only [hres] at h
                            cases hrd : h_scrut.read? Ω₁ with
                            | none => simp [hrd] at h
                            | some vs =>
                              cases vs with
                              | sym σ tyA | symB σ tyA =>
                                cases tyA with
                                | adt tyId rs ts cs_adt trs =>
                                  simp only [hrd] at h
                                  cases hexp : expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                                  | none => simp [hexp] at h
                                  | some enumBranches =>
                                    simp only [hexp, Bool.and_eq_true] at h
                                    have : sizeOf branches < sizeOf ss := by omega
                                    simp only [hp, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                      hres, hrd, hexp, Bool.and_eq_true]
                                    exact ⟨hCont joinState? h.1, tebCheckSymEnumArmsCompat?_to_checkSymEnumArms?
                                      Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post h.2⟩
                                | _ => simp [hrd] at h
                              | _ => simp [hrd] at h
                  | _ => cases h
                | Loop body =>
                  have hltB : sizeOf body.statements < 1 + sizeOf body := teb_sizeOf_loop_lt_stmt body
                  have hlp_lt : 1 + sizeOf body < sizeOf ss := by rw [hss]; simp +arith
                  have : sizeOf body.statements < sizeOf ss := Nat.lt_trans hltB hlp_lt
                  cases c with
                  | loop _ _ invState initRel bodyCerts brk0Join? =>
                    dsimp only at h ⊢
                    simp only [Bool.and_eq_true] at h
                    rcases h with ⟨_, hRest⟩
                    cases hrl : checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω₀ initRel with
                    | none => rw [hrl] at hRest; cases hRest
                    | some Ω_i =>
                      rw [hrl] at hRest; simp only [Bool.and_eq_true] at hRest
                      rcases hRest with ⟨⟨hInit, hCont⟩, hBody⟩
                      simp only [hInit, Bool.and_eq_true, Bool.true_and]
                      refine ⟨?_, tebCheckSymStmtsCompat?_to_checkSymStmts? invState body.statements bodyCerts _ hBody⟩
                      cases brk0Join? with
                      | none => exact hCont
                      | some Ω_a =>
                        simp only [Bool.and_eq_true] at hCont ⊢
                        exact ⟨hCont.1, tebCheckSymStmtsCompat?_to_checkSymStmts? Ω_a ss' cs' post hCont.2⟩
                  | _ => cases h
  termination_by (sizeOf ss, 0)
  decreasing_by
    all_goals (simp_wf; exact Prod.Lex.left _ _ (by omega))

  theorem tebCheckSymIntArmsCompat?_to_checkSymIntArms? {krate : Crate} {opaqueAdts : List TypeDeclId}
      {aliasFuel : Nat} {fd : FunDecl} {spec : SymOracleSpec} {argCount : Nat}
      {initRes? : Option InitSymResult} (Ω₁ : SymState) (rem : List (ConstExpr × Nat))
      (allBranches : List Block) (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      (h : tebCheckSymIntArmsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes?
        Ω₁ rem allBranches armCerts armEnds? joinState? armRels post = true) :
      checkSymIntArms? krate opaqueAdts aliasFuel fd spec argCount initRes?
        Ω₁ rem allBranches armCerts armEnds? joinState? armRels post = true := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at h
      (cases armCerts <;> cases armEnds? <;> cases armRels <;> simp [tebCheckSymIntArmsCompat?] at h);
        first | exact False.elim h | rw [checkSymIntArms?.eq_def]
    | cons hd rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at h
      rcases hd with ⟨c, brIdx⟩
      cases armCerts with
      | nil => rw [tebCheckSymIntArmsCompat?.eq_def] at h; dsimp only at h; cases h
      | cons ac acs =>
        cases armEnds? with
        | nil => rw [tebCheckSymIntArmsCompat?.eq_def] at h; dsimp only at h; cases h
        | cons ae aes =>
          cases armRels with
          | nil => rw [tebCheckSymIntArmsCompat?.eq_def] at h; dsimp only at h; cases h
          | cons ar ars =>
            rw [tebCheckSymIntArmsCompat?.eq_def] at h; dsimp only at h
            split at h <;> try cases h
            rename_i k blk hk hblk
            simp only [Bool.and_eq_true] at h
            have : sizeOf blk.statements < sizeOf allBranches := by
              have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
            rw [checkSymIntArms?.eq_def]; dsimp only
            split
            · rename_i k₁ blk₁ hk₁ hblk₁
              have heqB := Option.some.inj (hblk.symm.trans hblk₁); subst heqB
              simp only [Bool.and_eq_true]
              exact ⟨tebCheckArmCompat?_to_checkArm
                  (fun p' hp' => tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₁ blk.statements ac p' hp') h.1,
                tebCheckSymIntArmsCompat?_to_checkSymIntArms? Ω₁ rest allBranches acs aes joinState? ars post h.2⟩
            · rename_i hbad; exfalso; exact hbad k blk hk hblk
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))

  theorem tebCheckSymEnumArmsCompat?_to_checkSymEnumArms? {krate : Crate} {opaqueAdts : List TypeDeclId}
      {aliasFuel : Nat} {fd : FunDecl} {spec : SymOracleSpec} {argCount : Nat}
      {initRes? : Option InitSymResult} (Ω₁ : SymState) (rem : List ExpandEnumBranch)
      (dataBranches : List (ConstExpr × Nat)) (fallback : Nat) (allBranches : List Block)
      (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      (h : tebCheckSymEnumArmsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes?
        Ω₁ rem dataBranches fallback allBranches armCerts armEnds? joinState? armRels post = true) :
      checkSymEnumArms? krate opaqueAdts aliasFuel fd spec argCount initRes?
        Ω₁ rem dataBranches fallback allBranches armCerts armEnds? joinState? armRels post = true := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at h
      (cases armCerts <;> cases armEnds? <;> cases armRels <;> simp [tebCheckSymEnumArmsCompat?] at h);
        first | exact False.elim h | rw [checkSymEnumArms?.eq_def]
    | cons br rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at h
      cases armCerts with
      | nil => rw [tebCheckSymEnumArmsCompat?.eq_def] at h; dsimp only at h; cases h
      | cons ac acs =>
        cases armEnds? with
        | nil => rw [tebCheckSymEnumArmsCompat?.eq_def] at h; dsimp only at h; cases h
        | cons ae aes =>
          cases armRels with
          | nil => rw [tebCheckSymEnumArmsCompat?.eq_def] at h; dsimp only at h; cases h
          | cons ar ars =>
            rw [tebCheckSymEnumArmsCompat?.eq_def] at h; dsimp only at h
            split at h
            · rename_i blk hblk
              simp only [Bool.and_eq_true] at h
              have : sizeOf blk.statements < sizeOf allBranches := by
                have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
              rw [checkSymEnumArms?.eq_def]; dsimp only
              split
              · rename_i blk₁ hblk₁
                have heq := Option.some.inj (hblk.symm.trans hblk₁); subst heq
                simp only [Bool.and_eq_true]
                exact ⟨⟨h.1.1, tebCheckArmCompat?_to_checkArm
                    (fun p' hp' => tebCheckSymStmtsCompat?_to_checkSymStmts? br.state blk.statements ac p' hp') h.1.2⟩,
                  tebCheckSymEnumArmsCompat?_to_checkSymEnumArms? Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post h.2⟩
              · rename_i hnone; cases (hblk.symm.trans hnone)
            · cases h
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))
end

abbrev tebJoinPost (post : SymPost) : Option SymState → SymPost
  | some Ω_j => post.withNormal Ω_j
  | none => { post with normal? := none }

theorem extractArmWithJoinITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω_in : SymState} {joinState? armEnd? : Option SymState} {joinRel : List StateRelStep}
    {post : SymPost}
    {compatArm : SymPost → Bool}
    {extractArm : SymPost → Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hcompat : tebCheckArmCompat? krate opaqueAdts ctx.aliasFuel Ω_in joinState? armEnd? joinRel post compatArm = true)
    (hex : extractArmWithJoinITree? krate opaqueAdts ctx Ω_in joinState? armEnd? joinRel post extractArm = some it)
    (harm : ∀ post' it', compatArm post' = true → extractArm post' = some it' →
      ∀ e₁ e₂, EnvStateAgree Ω_in e₁ e₂ → ITreeRel (SymExitValRel post') (it' e₁) (it' e₂))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω_in env₁ env₂) :
    ITreeRel (SymExitValRel (tebJoinPost post joinState?)) (it env₁) (it env₂) := by
  dsimp only [tebCheckArmCompat?] at hcompat
  dsimp only [extractArmWithJoinITree?] at hex
  cases joinState? with
  | none =>
    cases armEnd? <;> exact harm _ it hcompat hex env₁ env₂ hagree
  | some Ω_join =>
    cases armEnd? with
    | none =>
      simp only [Option.map_eq_some_iff] at hex
      rcases hex with ⟨it_arm, hexArm, rfl⟩
      exact tebWrapPostWeaken_congr ctx (fun o Ω₁ hget => by
        cases o with
        | cont_normal => simp [SymPost.get] at hget
        | brk d | cont_loop d | ret => exact ⟨Ω₁, hget, fun _ _ h => ITreeRel.pure h⟩)
        (harm _ it_arm hcompat hexArm env₁ env₂ hagree)
    | some Ω_e =>
      simp only [Bool.and_eq_true] at hcompat
      rcases hcompat with ⟨⟨⟨⟨hal, hmono⟩, hcArm⟩, hrelAgree⟩, hrel⟩
      simp only [hal, hmono, Bool.and_self, ↓reduceIte] at hex
      cases hexArm : extractArm (post.withNormal Ω_e) with
      | none => simp [hexArm] at hex
      | some it_arm =>
        cases hexJ : extractStateRelTraceITree? krate opaqueAdts ctx Ω_e joinRel with
        | none => simp [hexArm, hexJ] at hex
        | some pJ =>
          rcases pJ with ⟨Ω_end, xf_join⟩
          simp only [hexArm, hexJ] at hex
          split at hex <;> try contradiction
          rename_i hbeq
          simp only [Option.some.injEq] at hex; subst hex
          have hbeqe := SymState.beq_sound hbeq; subst hbeqe
          exact tebWrapPostWeaken_normal_congr ctx
            (fun _ _ h => extractStateRelTraceITree?_congr ctx hrelAgree hexJ h)
            (harm _ it_arm hcArm hexArm env₁ env₂ hagree)

mutual
  private theorem tebExtractPlaceExprAtITree?_to_dagPrep {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (Ω : SymState) (pl : MiniRust.LLBC.Place) (sp : SymPlace) (Ω' : SymState)
        (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)),
        extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl = some (sp, Ω', it) →
        dagPrep_evalPlaceExprAt? krate opaqueAdts ctx.aliasFuel n Ω pl = some (sp, Ω')
    | 0, _, _, _, _, _, h => by simp [extractPlaceExprAtITree?] at h
    | n + 1, Ω, ⟨kind, ty⟩, sp, Ω', it, h => by
      cases kind with
      | Local x => simp only [extractPlaceExprAtITree?, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, _⟩; simp [dagPrep_evalPlaceExprAt?]
      | Global gid gs => simp only [extractPlaceExprAtITree?, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, _⟩; simp [dagPrep_evalPlaceExprAt?]
      | Projection base elem =>
        cases elem with
        | Deref | Field _ _ | PtrMetadata =>
          simp only [extractPlaceExprAtITree?, Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨sp₀, Ω₀, it₀⟩, hb, rfl, rfl, _⟩
          have hb' := tebExtractPlaceExprAtITree?_to_dagPrep ctx (n + 1) Ω base sp₀ Ω₀ it₀ hb
          simp [dagPrep_evalPlaceExprAt?, hb']
        | Index op fromEnd =>
          rw [extractPlaceExprAtITree?.eq_def] at h; dsimp only at h
          cases hb : extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base with
          | none => rw [hb] at h; cases h
          | some p =>
            rcases p with ⟨sp₀, Ω₁, itb⟩; rw [hb] at h; dsimp only at h
            cases ho : extractOperandAtITree? krate opaqueAdts ctx n Ω₁ op with
            | none => rw [ho] at h; cases h
            | some q =>
              rcases q with ⟨v_i, τ_i, Ω₂, ito⟩; cases τ_i <;> try (rw [ho] at h; cases h)
              rename_i sc; cases sc <;> try (rw [ho] at h; cases h)
              rename_i it'; cases it' <;> try (rw [ho] at h; cases h)
              rename_i u; cases u <;> simp only [ho] at h <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, _⟩
              have hb' := tebExtractPlaceExprAtITree?_to_dagPrep ctx (n + 1) Ω base sp₀ Ω₁ itb hb
              have ho' := tebExtractOperandAtITree?_to_dagPrep ctx n Ω₁ op v_i _ Ω₂ ito ho
              rw [dagPrep_evalPlaceExprAt?.eq_def]; simp only [hb', ho']; rfl
        | Subslice fOp tOp fromEnd =>
          rw [extractPlaceExprAtITree?.eq_def] at h; dsimp only at h
          cases hb : extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base with
          | none => rw [hb] at h; cases h
          | some p =>
            rcases p with ⟨sp₀, Ω₁, itb⟩; rw [hb] at h; dsimp only at h
            cases hf : extractOperandAtITree? krate opaqueAdts ctx n Ω₁ fOp with
            | none => rw [hf] at h; cases h
            | some q1 =>
              rcases q1 with ⟨vf, τf, Ω₂, itf⟩; cases τf <;> try (rw [hf] at h; cases h)
              rename_i sf; cases sf <;> try (rw [hf] at h; cases h)
              rename_i itf'; cases itf' <;> try (rw [hf] at h; cases h)
              rename_i uf; cases uf <;> simp only [hf] at h <;> try contradiction
              cases ht : extractOperandAtITree? krate opaqueAdts ctx n Ω₂ tOp with
              | none => rw [ht] at h; cases h
              | some q2 =>
                rcases q2 with ⟨vt, τt, Ω₃, itt⟩; cases τt <;> try (rw [ht] at h; cases h)
                rename_i st; cases st <;> try (rw [ht] at h; cases h)
                rename_i itt'; cases itt' <;> try (rw [ht] at h; cases h)
                rename_i ut; cases ut <;> simp only [ht] at h <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, _⟩
                have hb' := tebExtractPlaceExprAtITree?_to_dagPrep ctx (n + 1) Ω base sp₀ Ω₁ itb hb
                have hf' := tebExtractOperandAtITree?_to_dagPrep ctx n Ω₁ fOp vf _ Ω₂ itf hf
                have ht' := tebExtractOperandAtITree?_to_dagPrep ctx n Ω₂ tOp vt _ Ω₃ itt ht
                rw [dagPrep_evalPlaceExprAt?.eq_def]; simp only [hb', hf', ht']; rfl
        | Offset _ _ => simp [extractPlaceExprAtITree?] at h

  private theorem tebExtractOperandAtITree?_to_dagPrep {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState)
        (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)),
        extractOperandAtITree? krate opaqueAdts ctx n Ω op = some (v, ⟨τ, Ω', it⟩) →
        dagPrep_evalOperandAt? krate opaqueAdts ctx.aliasFuel n Ω op = some (v, τ, Ω')
    | _, Ω, .Const c, _, _, _, _, h => by
      rcases c with ⟨kd, ty⟩; cases kd with
      | Bool _ | Char _ | FnDef _ =>
        simp only [extractOperandAtITree?, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq; simp [dagPrep_evalOperandAt?]
      | Integer iv =>
        rcases iv with ⟨ity, ival⟩
        cases ity with
        | Unsigned u =>
          cases hu : UScalar.ofInt? 64 u ival <;> simp [extractOperandAtITree?, hu] at h
          rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq
          simp [dagPrep_evalOperandAt?, hu]
        | Signed i =>
          cases hi : IScalar.ofInt? 64 i ival <;> simp [extractOperandAtITree?, hi] at h
          rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq
          simp [dagPrep_evalOperandAt?, hi]
      | Adt var? args =>
        cases var? <;> cases args <;> simp only [extractOperandAtITree?, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h <;> try contradiction
        rcases h with ⟨rfl, hτ, heq⟩; cases hτ; cases heq; simp [dagPrep_evalOperandAt?]
      | _ => simp [extractOperandAtITree?] at h
    | n, Ω, .Copy pl, v, τ, Ω', it, h => by
      rw [extractOperandAtITree?.eq_def] at h; dsimp only at h
      cases hp : extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, itp⟩; rw [hp] at h; dsimp only at h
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
          have hp' := tebExtractPlaceExprAtITree?_to_dagPrep ctx n Ω pl sp _ itp hp
          simp only [dagPrep_evalOperandAt?, hp', hbnd, Bool.false_eq_true, ↓reduceIte,
            hres, ht, hrd, hty, hcond, href, Option.map_some]
    | n, Ω, .Move pl, v, τ, Ω', it, h => by
      rw [extractOperandAtITree?.eq_def] at h; dsimp only at h
      cases hp : extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sp, Ω_pl, itp⟩; rw [hp] at h; dsimp only at h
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
          have hp' := tebExtractPlaceExprAtITree?_to_dagPrep ctx n Ω pl sp _ itp hp
          rw [dagPrep_evalOperandAt?.eq_def]; dsimp only
          rw [hp']; dsimp only
          simp only [hbnd, Bool.false_eq_true, ↓reduceIte, hres, hal, hrd, hty, hcond, hw, Option.map_some]
end

private theorem tebSwitchBoolTry_eq_none2 {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (Ω₀ : SymState) (data : SwitchData) (branches : List Block)
    (f_arm : (Ω₁ : SymState) → (blk : Block) →
      sizeOf blk.statements < 1 + sizeOf data + sizeOf branches →
      Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))
    (htbNone : ∀ b Ω₁ blk,
      dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee =
        some (.bool b, .scalar .Bool, Ω₁) →
      branches[switchTargetIdx data.branches data.fallback fun c =>
        match constExprMatchInt? c with | some n => (n != 0) == b | none => false]? = some blk → False) :
    (match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
     | some (.bool b, ⟨.scalar .Bool, Ω₁, it_s⟩) =>
       let idx := switchTargetIdx data.branches data.fallback fun c =>
         match constExprMatchInt? c with | some n => (n != 0) == b | none => false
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
    have hdp := tebExtractOperandAtITree?_to_dagPrep ctx 16 Ω₀ data.scrutinee v_op τ_op Ω_op it_op hex
    cases v_op <;> cases τ_op <;> try rfl
    rename_i b sc; cases sc <;> try rfl
    dsimp only; split
    · rename_i blk hget; exact False.elim (htbNone b Ω_op blk hdp hget)
    · rfl

private def tebSumRel {α₁ α₂ β₁ β₂ : Type} (R : α₁ → α₂ → Prop) (S : β₁ → β₂ → Prop) :
    α₁ ⊕ β₁ → α₂ ⊕ β₂ → Prop
  | .inl a₁, .inl a₂ => R a₁ a₂
  | .inr b₁, .inr b₂ => S b₁ b₂
  | _, _ => False

private theorem tebITreeRelN_loopAux {E : Effect.{0}} {A₁ A₂ B₁ B₂ : Type}
    (R : A₁ → A₂ → Prop) (S : B₁ → B₂ → Prop)
    {b₁ : A₁ → ITree E (A₁ ⊕ B₁)} {b₂ : A₂ → ITree E (A₂ ⊕ B₂)}
    (hb : ∀ a₁ a₂, R a₁ a₂ → ITreeRel (tebSumRel R S) (b₁ a₁) (b₂ a₂)) :
    ∀ {n : Nat} {u₁ : ITree E (A₁ ⊕ B₁)} {u₂ : ITree E (A₂ ⊕ B₂)},
      ITreeRelN (tebSumRel R S) n u₁ u₂ →
      ITreeRelN S n (Aeneas.ITree.loopAux b₁ u₁) (Aeneas.ITree.loopAux b₂ u₂)
  | 0, _, _, _ => trivial
  | n + 1, u₁, u₂, hu => by
    dsimp only [ITreeRelN] at hu ⊢
    rw [loopAux_unfold, loopAux_unfold]
    cases hu₁ : u₁.unfold <;> cases hu₂ : u₂.unfold <;> simp only [hu₁, hu₂] at hu ⊢
    · rename_i r₁ r₂
      cases r₁ with
      | inl a₁ =>
        cases r₂ with
        | inl a₂ => exact tebITreeRelN_loopAux R S hb (hb a₁ a₂ hu n)
        | inr _ => cases hu
      | inr c₁ =>
        cases r₂ with
        | inl _ => cases hu
        | inr c₂ => exact hu
    · exact tebITreeRelN_loopAux R S hb hu
    · rcases hu with ⟨rfl, hk⟩; exact ⟨rfl, fun o₁ o₂ ho => tebITreeRelN_loopAux R S hb (hk o₁ o₂ ho)⟩

private theorem tebITreeRel_loop {E : Effect.{0}} {A₁ A₂ B₁ B₂ : Type}
    (R : A₁ → A₂ → Prop) (S : B₁ → B₂ → Prop)
    {b₁ : A₁ → ITree E (A₁ ⊕ B₁)} {b₂ : A₂ → ITree E (A₂ ⊕ B₂)}
    (hb : ∀ a₁ a₂, R a₁ a₂ → ITreeRel (tebSumRel R S) (b₁ a₁) (b₂ a₂))
    {a₁ : A₁} {a₂ : A₂} (ha : R a₁ a₂) :
    ITreeRel S (Aeneas.ITree.loop b₁ a₁) (Aeneas.ITree.loop b₂ a₂) :=
  fun n => tebITreeRelN_loopAux R S hb (hb a₁ a₂ ha n)

private theorem tebFoldl_insertBack_congr' {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {α : Type _} (xs : List α)
    (step : SymExecEnv ctx → α → SymExecEnv ctx)
    (hstep : ∀ (a₁ a₂ : SymExecEnv ctx) (x : α),
      a₁.slots = a₂.slots → a₁.backs = a₂.backs →
      (step a₁ x).slots = (step a₂ x).slots ∧
      (step a₁ x).backs = (step a₂ x).backs ∧
      (step a₁ x).vals = a₁.vals ∧
      (step a₂ x).vals = a₂.vals)
    {e₁ e₂ : SymExecEnv ctx} (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs) :
    (xs.foldl step e₁).slots = (xs.foldl step e₂).slots ∧
    (xs.foldl step e₁).backs = (xs.foldl step e₂).backs ∧
    (xs.foldl step e₁).vals = e₁.vals ∧
    (xs.foldl step e₂).vals = e₂.vals := by
  induction xs generalizing e₁ e₂ with
  | nil => exact ⟨hs, hb, rfl, rfl⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := hstep e₁ e₂ x hs hb
    have ih' := ih h1 h2
    exact ⟨ih'.1, ih'.2.1, ih'.2.2.1.trans h3, ih'.2.2.2.trans h4⟩

private theorem tebPrePackAdtBacks_congr' {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (abs : List RegionAbs) (σ : SymId)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vid? : Option VariantId) (fieldTys : List SymTy) (origTup : rightProdType (fieldTys.map ctx.carrier))
    (fields : List (SymId × SymTy)) {e₁ e₂ : SymExecEnv ctx}
    (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs) :
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₁).slots =
      (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₂).slots ∧
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₁).backs =
      (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₂).backs ∧
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₁).vals = e₁.vals ∧
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₂).vals = e₂.vals :=
  tebFoldl_insertBack_congr' abs _
    (fun a₁ a₂ A hs' hb' => by
      dsimp only
      split
      · exact ⟨hs', hb', rfl, rfl⟩
      · exact ⟨hs', by funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb'], rfl, rfl⟩)
    hs hb

private theorem tebBindSymPairsTyped?_isSome_iff' {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (pairs : List (SymId × SymTy)) (vs : List (Σ τ : SymTy, ctx.carrier τ))
      (Γ₁ Γ₂ : SymValEnv ctx),
      (bindSymPairsTyped? ctx pairs vs Γ₁).isSome ↔
        (bindSymPairsTyped? ctx pairs vs Γ₂).isSome
  | [], vs, _, _ => by cases vs <;> simp [bindSymPairsTyped?]
  | (σ₀, τ₀) :: ps, vs, Γ₁, Γ₂ => by
    cases vs with
    | nil => simp [bindSymPairsTyped?]
    | cons p vs' =>
      rcases p with ⟨τv, a⟩
      dsimp only [bindSymPairsTyped?]
      split
      · exact tebBindSymPairsTyped?_isSome_iff' ctx ps vs' _ _
      · simp

private def tebSwContCheck (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (Ω₀ : SymState) (ss' : List Statement) (cs' : List SymStmtCert) (post : SymPost) :
    Option SymState → Bool
  | some Ω_j =>
    Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
    tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss' cs' post
  | none => cs'.isEmpty

private noncomputable def tebFinishSwFn {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (Ω₀ : SymState) (ss' : List Statement) (cs' : List SymStmtCert) (post : SymPost)
    (xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
    (joinState? : Option SymState)
    (it_sw : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :
    Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) :=
  match joinState? with
  | some Ω_j =>
    if Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j then
      (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
        Ω_j ss' cs' post).map fun it_ss =>
        fun env => xfR env >>= fun env₁ => xfS env₁ >>= fun env => do
          match ← it_sw env with
          | .normal env' => it_ss env'
          | .brk d env' => pure (.brk d env')
          | .contLoop d env' => pure (.contLoop d env')
          | .ret env' => pure (.ret env')
    else none
  | none =>
    if cs'.isEmpty then some (fun env => xfR env >>= fun env₁ => xfS env₁ >>= it_sw) else none

private theorem tebBoolScrut_copyNotVariant {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω₀ : SymState} {scr : Operand} {bv : Bool} {Ω₁ : SymState}
    (ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ scr = some (.bool bv, .scalar .Bool, Ω₁)) :
    ∀ pl sp Ω_pl it_pl t v_raw tyId vid disc fs,
      scr = .Copy pl →
      extractPlaceExprITree? krate opaqueAdts ctx Ω₀ pl = some (sp, Ω_pl, it_pl) →
      resolvePlaceRead? Ω_pl sp 16 = some t →
      t.read? Ω_pl = some v_raw →
      v_raw.stripLoans ≠ .variant tyId vid disc fs := by
  intro pl sp Ω_pl it_pl t v_raw tyId vid disc fs hscr hexPl hres hrd hvar
  subst hscr
  have hdp := tebExtractPlaceExprAtITree?_to_dagPrep ctx 16 Ω₀ pl sp Ω_pl it_pl hexPl
  simp only [dagPrep_evalOperand?, dagPrep_evalOperandAt?, hdp] at ho
  split at ho <;> try cases ho
  rw [hres] at ho; dsimp only at ho
  split at ho <;> try cases ho
  rw [hrd] at ho
  cases hpt : placeSymTy? krate ctx.aliasFuel pl <;> rw [hpt] at ho <;> try cases ho
  dsimp only at ho
  split at ho <;> try cases ho
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at ho
  rcases ho with ⟨⟨v_c, ns, n'⟩, href, hvb, _⟩
  cases hvb
  rw [dagPrep_refreshCopyVal?.eq_def] at href
  cases hv : v_raw.stripLoans with
  | bool _ => rw [hv] at hvar; cases hvar
  | tuple _ | variant _ _ _ _ | array _ _ =>
    rw [hv] at href; dsimp only at href
    rw [Option.map_eq_some_iff] at href; rcases href with ⟨_, _, hmk⟩; cases hmk
  | _ => rw [hv] at href; simp at href

private theorem tebFinishSw_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {spec : SymOracleSpec} {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ : SymState} {c : SymStmtCert} {ss' : List Statement} {cs' : List SymStmtCert} {post : SymPost}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf c) with
      | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ (tebPreRelOf c)
      | none => false) = true)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω (tebPreReorgOf c) (tebPreRelOf c) = some (Ω₀, xfR, xfS))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂)
    (joinState? : Option SymState)
    (it_sw : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))
    (hcCont : tebSwContCheck krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₀ ss' cs' post joinState? = true)
    (hexSw : tebFinishSwFn krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
      Ω₀ ss' cs' post xfR xfS joinState? it_sw = some it)
    (hsw : ∀ e₁ e₂, EnvStateAgree Ω₀ e₁ e₂ →
      ITreeRel (SymExitValRel (tebJoinPost post joinState?)) (it_sw e₁) (it_sw e₂))
    (ih_cont : ∀ (Ω_j : SymState) {it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs' post = true →
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_j ss' cs' post = some it_ss →
      ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω_j e₁ e₂ → ITreeRel (SymExitValRel post) (it_ss e₁) (it_ss e₂)) :
    ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
  have wrapPre : ∀ {it_inner : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      (∀ e₁ e₂, EnvStateAgree Ω₀ e₁ e₂ → ITreeRel (SymExitValRel post) (it_inner e₁) (it_inner e₂)) →
      ITreeRel (SymExitValRel post)
        (xfR env₁ >>= fun env₁' => xfS env₁' >>= it_inner)
        (xfR env₂ >>= fun env₂' => xfS env₂' >>= it_inner) := fun hinner =>
    extractPreITree?_congr ctx hpreOk hexPre hagree hinner
  cases joinState? with
  | none =>
    dsimp only [tebSwContCheck] at hcCont
    dsimp only [tebFinishSwFn] at hexSw
    simp only [hcCont, ↓reduceIte, Option.some.injEq] at hexSw; subst hexSw
    refine wrapPre fun e₁ e₂ h0 => ITreeRel.mono (fun x y hxy => ?_) (hsw e₁ e₂ h0)
    cases x <;> cases y <;> simp only [SymExitValRel, tebJoinPost] at hxy ⊢ <;> try exact False.elim hxy
    · rcases hxy with ⟨_, hc, _⟩; simp [SymPost.get] at hc
    · exact hxy
    · exact hxy
    · exact hxy
  | some Ω_j =>
    dsimp only [tebSwContCheck] at hcCont; simp only [Bool.and_eq_true] at hcCont
    dsimp only [tebFinishSwFn] at hexSw
    simp only [hcCont.1.1, hcCont.1.2, Bool.and_self, ↓reduceIte, Option.map_eq_some_iff] at hexSw
    rcases hexSw with ⟨it_ss, hexSS, rfl⟩
    refine wrapPre fun e₁ e₂ h0 => ITreeRel.bind (hsw e₁ e₂ h0) fun x y hxy => ?_
    cases x <;> cases y <;> simp only [SymExitValRel, tebJoinPost] at hxy <;> try exact False.elim hxy
    · rcases hxy with ⟨Ω₂, hget, h1⟩
      simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hget; subst hget
      exact ih_cont Ω_j hcCont.2 hexSS h1
    · rcases hxy with ⟨rfl, Ω₂, hget, h1⟩; exact ITreeRel.pure ⟨rfl, Ω₂, hget, h1⟩
    · rcases hxy with ⟨rfl, Ω₂, hget, h1⟩; exact ITreeRel.pure ⟨rfl, Ω₂, hget, h1⟩
    · rcases hxy with ⟨Ω₂, hget, h1⟩; exact ITreeRel.pure ⟨Ω₂, hget, h1⟩

private theorem tebEvalSwConcrete_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {spec : SymOracleSpec} {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ : SymState} {data : SwitchData} {branches : List Block}
    {ss' : List Statement} {cs' : List SymStmtCert} {post : SymPost}
    {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {armCerts : List SymStmtCert} {armEnd? joinState? : Option SymState} {joinRel : List StateRelStep}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω preReorg with
      | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ preRel
      | none => false) = true)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω preReorg preRel = some (Ω₀, xfR, xfS))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂)
    (hcompSw : (match
        match dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
        | some (.bool b, .scalar .Bool, Ω₁) =>
          let idx := switchTargetIdx data.branches data.fallback fun c =>
            match constExprMatchInt? c with | some n => (n != 0) == b | none => false
          match _hblk : branches[idx]? with
          | some blk =>
            some (tebSwContCheck krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₀ ss' cs' post joinState? &&
              tebCheckArmCompat? krate opaqueAdts ctx.aliasFuel Ω₁ joinState? armEnd? joinRel post
                (tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts))
          | none => none
        | _ => none with
      | some b => b
      | none =>
        match data.scrutinee with
        | .Copy pl =>
          match dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
          | some (sp, Ω₁) =>
            if !dagPrep_checkPlaceBounds Ω₁ sp then false
            else match resolvePlaceRead? Ω₁ sp 16 with
            | some t =>
              if !t.isHoleTarget then false
              else match t.read? Ω₁, placeSymTy? krate ctx.aliasFuel pl with
              | some v_raw, some adtTy =>
                match v_raw.stripLoans with
                | .variant tyId vid disc fs =>
                  if !valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy then false
                  else
                    let idx := switchTargetIdx data.branches data.fallback fun c =>
                      match constExprMatchInt? c with | some n => n == disc | none => false
                    match _hblk : branches[idx]? with
                    | some blk =>
                      tebSwContCheck krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₀ ss' cs' post joinState? &&
                      tebCheckArmCompat? krate opaqueAdts ctx.aliasFuel Ω₁ joinState? armEnd? joinRel post
                        (tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts)
                    | none => false
                | _ => false
              | _, _ => false
            | none => false
          | none => false
        | _ => false) = true)
    (hex : (match
        (match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
         | some (.bool b, ⟨.scalar .Bool, Ω₁, it_s⟩) =>
           let idx := switchTargetIdx data.branches data.fallback fun c =>
             match constExprMatchInt? c with | some n => (n != 0) == b | none => false
           match hget : branches[idx]? with
           | some blk =>
             have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hget
             (extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
               (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                 Ω₁ blk.statements armCerts)).map
               fun (it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) =>
                 fun env => do let (env₁, _) ← it_s env; it_br env₁
           | none => none
         | _ => none).orElse
        (fun _ =>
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
                        match constExprMatchInt? c with | some n => n == disc | none => false
                      match hget : branches[idx]? with
                      | some blk =>
                        have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hget
                        (extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
                          (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                            Ω₁ blk.statements armCerts)).map
                          fun (it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) =>
                            fun env => do let env₁ ← it_pl env; it_br env₁
                      | none => none
                  | _ => none
                | _, _ => none
              | none => none
            | none => none
          | _ => none) with
      | some (it_sw : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) =>
        tebFinishSwFn krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₀ ss' cs' post xfR xfS joinState? it_sw
      | none => none) = some it)
    (ih_blk : ∀ (Ω₁ : SymState) (blk : Block) (ac : List SymStmtCert) (p' : SymPost)
        {it' : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
        sizeOf blk.statements < 1 + sizeOf data + sizeOf branches →
        tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements ac p' = true →
        evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω₁ blk.statements ac p' = some it' →
        ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω₁ e₁ e₂ → ITreeRel (SymExitValRel p') (it' e₁) (it' e₂))
    (ih_cont : ∀ (Ω_j : SymState) {it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs' post = true →
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_j ss' cs' post = some it_ss →
      ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω_j e₁ e₂ → ITreeRel (SymExitValRel post) (it_ss e₁) (it_ss e₂)) :
    ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
  let doFin := @tebFinishSw_congr Eff krate opaqueAdts fd ctx sglob dropOracle callOracle spec argCount initRes?
    Ω Ω₀ (.switchConcrete preReorg preRel armCerts armEnd? joinState? joinRel) ss' cs' post xfR xfS it
    hpreOk hexPre env₁ env₂ hagree
  split at hcompSw
  · rename_i b htb
    subst hcompSw
    cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
    | none => rw [ho] at htb; cases htb
    | some p =>
      rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at htb
      cases vs <;> cases τs <;> try cases htb
      rename_i bv sc; cases sc <;> try cases htb
      dsimp only at htb
      split at htb
      · rename_i blk hblk
        simp only [Option.some.injEq, Bool.and_eq_true] at htb
        have hlt_b : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hblk
        obtain ⟨it_s, hexS, _, _⟩ := extractOperandITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω₀) ho
        have hEnumNone :
            (match data.scrutinee with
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
                           match constExprMatchInt? c with | some n => n == disc | none => false
                         match hget : branches[idx]? with
                         | some blk =>
                           have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hget
                           (extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
                             (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                               Ω₁ blk.statements armCerts)).map
                             fun (it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) =>
                               fun env => do let env₁ ← it_pl env; it_br env₁
                         | none => none
                     | _ => none
                   | _, _ => none
                 | none => none
               | none => none
             | _ => none) = (none : Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) := by
          cases hscr : data.scrutinee with
          | Const _ | Move _ => rfl
          | Copy pl =>
            dsimp only
            cases hexPl : extractPlaceExprITree? krate opaqueAdts ctx Ω₀ pl with
            | none => rfl
            | some q =>
              rcases q with ⟨sp_e, Ω_e, it_pl⟩; dsimp only; split <;> try rfl
              cases hresE : resolvePlaceRead? Ω_e sp_e 16 with
              | none => rfl
              | some t_e =>
                dsimp only; split <;> try rfl
                cases hrdE : t_e.read? Ω_e <;> cases placeSymTy? krate ctx.aliasFuel pl <;> try rfl
                rename_i v_raw _; dsimp only
                split <;> try rfl
                rename_i tyId vid disc fs heqVar
                exact False.elim (tebBoolScrut_copyNotVariant ctx ho pl sp_e Ω_e it_pl t_e v_raw tyId vid disc fs hscr hexPl hresE hrdE heqVar)
        rw [Option.orElse.eq_def, hexS, hEnumNone] at hex; dsimp only at hex
        split at hex
        · rename_i it_sw ha
          split at ha
          · rename_i a htry
            simp only [Option.some.injEq] at ha; subst ha
            split at htry
            · rename_i blk' hblk'
              have heqB := Option.some.inj (hblk.symm.trans hblk'); subst heqB
              cases hexArm : extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
                  (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                    Ω₁ blk.statements armCerts) with
              | none => rw [hexArm] at htry; cases htry
              | some it_br =>
                rw [hexArm] at htry; simp only [Option.map_some, Option.some.injEq] at htry; subst htry
                refine doFin joinState? _ htb.1 hex ?_ ih_cont
                intro e₁ e₂ h0
                refine ITreeRel.bind
                  (extractOperandITree?_congr ctx (fun _ _ => False) hexS h0.to_P)
                  fun ⟨e₁', a₁⟩ ⟨e₂', a₂⟩ ⟨h1, _⟩ =>
                    extractArmWithJoinITree?_congr ctx htb.2 hexArm
                      (fun p' it' hp' hex' e₁'' e₂'' h'' =>
                        ih_blk Ω₁ blk armCerts p' hlt_b hp' hex' h'')
                      ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (.inl ht)⟩
            · cases htry
          · cases ha
        · cases hex
      · cases htb
  · rename_i htb
    have htbN : ∀ b Ω₁ blk,
        dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee =
          some (.bool b, .scalar .Bool, Ω₁) →
        branches[switchTargetIdx data.branches data.fallback fun c =>
          match constExprMatchInt? c with | some n => (n != 0) == b | none => false]? = some blk → False := by
      intro b Ω₁ blk ho hg; rw [ho] at htb; dsimp only at htb; split at htb
      · cases htb
      · rename_i hno; cases (hg.symm.trans hno)
    have hnoneB := tebSwitchBoolTry_eq_none2 ctx Ω₀ data branches
      (fun Ω₁ blk _ => extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
        (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₁ blk.statements armCerts))
      htbN
    rw [Option.orElse.eq_def] at hex; dsimp only at hex
    have hnoneB' : (match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
      | some (.bool b, ⟨.scalar .Bool, Ω₁, it_s⟩) =>
        let idx := switchTargetIdx data.branches data.fallback fun c =>
          match constExprMatchInt? c with | some n => (n != 0) == b | none => false
        match hget : branches[idx]? with
        | some blk =>
          have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hget
          (extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
            (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
              Ω₁ blk.statements armCerts)).map
            fun (it_br : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) =>
              fun env => do let (env₁, _) ← it_s env; it_br env₁
        | none => none
      | _ => none) = (none : Option (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx)))) := hnoneB
    rw [hnoneB'] at hex; dsimp only at hex
    cases hscr : data.scrutinee with
    | Const _ | Move _ => simp [hscr] at hcompSw
    | Copy pl =>
      simp only [hscr] at hcompSw hex
      cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
      | none => simp [hp] at hcompSw
      | some p =>
        rcases p with ⟨sp, Ω₁⟩; simp only [hp] at hcompSw
        cases hb : dagPrep_checkPlaceBounds Ω₁ sp with
        | false => simp [hb] at hcompSw
        | true =>
          simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcompSw
          cases hrr : resolvePlaceRead? Ω₁ sp 16 with
          | none => simp [hrr] at hcompSw
          | some t =>
            simp only [hrr] at hcompSw
            cases ht : t.isHoleTarget with
            | false => simp [ht] at hcompSw
            | true =>
              simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcompSw
              cases hrd : t.read? Ω₁ with
              | none => simp [hrd] at hcompSw
              | some v_raw =>
                cases hpt : placeSymTy? krate ctx.aliasFuel pl with
                | none => simp [hrd, hpt] at hcompSw
                | some adtTy =>
                  simp only [hrd, hpt] at hcompSw
                  cases hstr : v_raw.stripLoans with
                  | variant tyId vid disc fs =>
                    simp only [hstr] at hcompSw
                    cases hmty : valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy with
                    | false => simp [hmty] at hcompSw
                    | true =>
                      simp only [hmty, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcompSw
                      split at hcompSw
                      · rename_i blk hblk
                        simp only [Bool.and_eq_true] at hcompSw
                        have hlt_b : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hblk
                        obtain ⟨it_pl, hexPl, _, _⟩ := extractPlaceExprITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω₀) hp
                        simp only [hexPl, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          hrr, ht, hrd, hpt, hstr, hmty] at hex
                        split at hex
                        · rename_i it_sw ha
                          split at ha
                          · rename_i blk' hblk'
                            have heqB := Option.some.inj (hblk.symm.trans hblk'); subst heqB
                            cases hexArm : extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? armEnd? joinRel post
                                (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                                  Ω₁ blk.statements armCerts) with
                            | none => rw [hexArm] at ha; cases ha
                            | some it_br =>
                              rw [hexArm] at ha; simp only [Option.map_some, Option.some.injEq] at ha; subst ha
                              refine doFin joinState? _ hcompSw.1 hex ?_ ih_cont
                              intro e₁ e₂ h0
                              refine ITreeRel.bind
                                (extractPlaceExprITree?_congr ctx (fun _ _ => False) hexPl h0.to_P)
                                fun e₁' e₂' h1 =>
                                  extractArmWithJoinITree?_congr ctx hcompSw.2 hexArm
                                    (fun p' it' hp' hex' e₁'' e₂'' h'' =>
                                      ih_blk Ω₁ blk armCerts p' hlt_b hp' hex' h'')
                                    h1.to_agree
                          · rename_i hno; cases (hblk.symm.trans hno)
                        · cases hex
                      · cases hcompSw
                  | _ => simp [hstr] at hcompSw

private theorem tebEvalSwSym_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {spec : SymOracleSpec} {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ : SymState} {data : SwitchData} {branches : List Block}
    {ss' : List Statement} {cs' : List SymStmtCert} {post : SymPost}
    {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {tCerts fCerts : List SymStmtCert} {tEnd? fEnd? joinState? : Option SymState} {tRel fRel : List StateRelStep}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω preReorg with
      | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ preRel
      | none => false) = true)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω preReorg preRel = some (Ω₀, xfR, xfS))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂)
    (hcomp : (match dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
      | some (.sym _ (.scalar .Bool), .scalar .Bool, Ω₁) =>
        let idxT := switchTargetIdx data.branches data.fallback fun c =>
          match constExprMatchInt? c with | some n => n != 0 | none => false
        let idxF := switchTargetIdx data.branches data.fallback fun c =>
          match constExprMatchInt? c with | some n => n == 0 | none => false
        match hT : branches[idxT]?, hF : branches[idxF]? with
        | some blkT, some blkF =>
          have : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hT
          have : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hF
          tebSwContCheck krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₀ ss' cs' post joinState? &&
          tebCheckArmCompat? krate opaqueAdts ctx.aliasFuel Ω₁ joinState? tEnd? tRel post
            (tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blkT.statements tCerts) &&
          tebCheckArmCompat? krate opaqueAdts ctx.aliasFuel Ω₁ joinState? fEnd? fRel post
            (tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blkF.statements fCerts)
        | _, _ => false
      | _ => false) = true)
    (hex : (match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
      | some (.sym _ (.scalar .Bool), ⟨.scalar .Bool, Ω₁, it_s⟩) =>
        let idxT := switchTargetIdx data.branches data.fallback fun c =>
          match constExprMatchInt? c with | some n => n != 0 | none => false
        let idxF := switchTargetIdx data.branches data.fallback fun c =>
          match constExprMatchInt? c with | some n => n == 0 | none => false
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
            tebFinishSwFn krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
              Ω₀ ss' cs' post xfR xfS joinState?
              fun env => do
                let (env₁, a_b) ← it_s env
                let b : Bool := cast ctx.carrier_bool a_b
                if b then it_T env₁ else it_F env₁
          | _, _ => none
        | _, _ => none
      | _ => none) = some it)
    (ih_blk : ∀ (Ω₁ : SymState) (blk : Block) (ac : List SymStmtCert) (p' : SymPost)
        {it' : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
        sizeOf blk.statements < 1 + sizeOf data + sizeOf branches →
        tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements ac p' = true →
        evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω₁ blk.statements ac p' = some it' →
        ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω₁ e₁ e₂ → ITreeRel (SymExitValRel p') (it' e₁) (it' e₂))
    (ih_cont : ∀ (Ω_j : SymState) {it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs' post = true →
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_j ss' cs' post = some it_ss →
      ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω_j e₁ e₂ → ITreeRel (SymExitValRel post) (it_ss e₁) (it_ss e₂)) :
    ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
  let doFin := @tebFinishSw_congr Eff krate opaqueAdts fd ctx sglob dropOracle callOracle spec argCount initRes?
    Ω Ω₀ (.switchSym preReorg preRel tCerts fCerts tEnd? fEnd? joinState? tRel fRel) ss' cs' post xfR xfS it
    hpreOk hexPre env₁ env₂ hagree
  cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
  | none => rw [ho] at hcomp; cases hcomp
  | some p =>
    rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at hcomp
    cases vs with
    | sym σ_s tyv =>
      cases τs with
      | scalar sc =>
        cases tyv with
        | scalar scv =>
          cases scv <;> cases sc <;> try (simp only at hcomp; cases hcomp; done)
          dsimp only at hcomp
          split at hcomp
          · rename_i blkT blkF hT hF
            simp only [Bool.and_eq_true] at hcomp
            have hltT : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hT
            have hltF : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hF
            obtain ⟨it_s, hexS, _, _⟩ := extractOperandITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω₀) ho
            rw [hexS] at hex; dsimp only at hex
            split at hex
            · rename_i blkT' blkF' hT' hF'
              have heqT := Option.some.inj (hT.symm.trans hT'); subst heqT
              have heqF := Option.some.inj (hF.symm.trans hF'); subst heqF
              cases hexT : extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? tEnd? tRel post
                  (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                    Ω₁ blkT.statements tCerts) with
              | none => rw [hexT] at hex; cases hex
              | some it_T =>
                cases hexF : extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? fEnd? fRel post
                    (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                      Ω₁ blkF.statements fCerts) with
                | none => rw [hexT, hexF] at hex; cases hex
                | some it_F =>
                  rw [hexT, hexF] at hex; dsimp only at hex
                  refine doFin joinState? _ hcomp.1.1 hex ?_ ih_cont
                  intro e₁ e₂ h0
                  refine ITreeRel.bind
                    (extractOperandITree?_congr ctx (fun _ _ => False) hexS h0.to_P)
                    fun ⟨e₁', a₁⟩ ⟨e₂', a₂⟩ ⟨h1, ha, _⟩ => by
                      subst ha; dsimp only
                      split
                      · exact extractArmWithJoinITree?_congr ctx hcomp.1.2 hexT
                          (fun p' it' hp' hex' e₁'' e₂'' h'' =>
                            ih_blk Ω₁ blkT tCerts p' hltT hp' hex' h'')
                          ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (.inl ht)⟩
                      · exact extractArmWithJoinITree?_congr ctx hcomp.2 hexF
                          (fun p' it' hp' hex' e₁'' e₂'' h'' =>
                            ih_blk Ω₁ blkF fCerts p' hltF hp' hex' h'')
                          ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (.inl ht)⟩
            · exfalso; rename_i hbad; exact hbad blkT blkF hT hF
          · cases hcomp
        | _ => simp only at hcomp; cases hcomp
      | _ => simp only at hcomp; cases hcomp
    | _ => simp only at hcomp; cases hcomp

private theorem tebEvalSwInt_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {spec : SymOracleSpec} {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ : SymState} {data : SwitchData} {branches : List Block}
    {ss' : List Statement} {cs' : List SymStmtCert} {post : SymPost}
    {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {armCerts : List (List SymStmtCert)} {defCerts : List SymStmtCert}
    {armEnds? : List (Option SymState)} {defEnd? joinState? : Option SymState}
    {armRels : List (List StateRelStep)} {defRel : List StateRelStep}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω preReorg with
      | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ preRel
      | none => false) = true)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω preReorg preRel = some (Ω₀, xfR, xfS))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂)
    (hcomp : (match dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
      | some (_, .scalar (.Integer _), Ω₁) =>
        match hD : branches[data.fallback]? with
        | some blkD =>
          have : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hD
          tebSwContCheck krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₀ ss' cs' post joinState? &&
          tebCheckSymIntArmsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
            Ω₁ data.branches branches armCerts armEnds? joinState? armRels post &&
          tebCheckArmCompat? krate opaqueAdts ctx.aliasFuel Ω₁ joinState? defEnd? defRel post
            (tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blkD.statements defCerts)
        | none => false
      | _ => false) = true)
    (hex : (match extractOperandITree? krate opaqueAdts ctx Ω₀ data.scrutinee with
      | some (_, ⟨.scalar (.Integer ity), Ω₁, it_s⟩) =>
        match hget : branches[data.fallback]? with
        | some blkD =>
          have : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hget
          match evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  Ω₁ data.branches branches armCerts armEnds? joinState? armRels post,
                extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? defEnd? defRel post
                  (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                    Ω₁ blkD.statements defCerts) with
          | some it_arms, some it_def =>
            tebFinishSwFn krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
              Ω₀ ss' cs' post xfR xfS joinState?
              fun env => do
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
      | _ => none) = some it)
    (ih_blk : ∀ (Ω₁ : SymState) (blk : Block) (ac : List SymStmtCert) (p' : SymPost)
        {it' : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
        sizeOf blk.statements < 1 + sizeOf data + sizeOf branches →
        tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements ac p' = true →
        evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω₁ blk.statements ac p' = some it' →
        ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω₁ e₁ e₂ → ITreeRel (SymExitValRel p') (it' e₁) (it' e₂))
    (ih_int : ∀ (Ω₁ : SymState)
        {it_arms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))},
        tebCheckSymIntArmsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
          Ω₁ data.branches branches armCerts armEnds? joinState? armRels post = true →
        evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₁ data.branches branches armCerts armEnds? joinState? armRels post = some it_arms →
        ∀ p ∈ it_arms, ∀ e₁ e₂, EnvStateAgree Ω₁ e₁ e₂ →
          ITreeRel (SymExitValRel (tebJoinPost post joinState?)) (p.2 e₁) (p.2 e₂))
    (ih_cont : ∀ (Ω_j : SymState) {it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs' post = true →
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_j ss' cs' post = some it_ss →
      ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω_j e₁ e₂ → ITreeRel (SymExitValRel post) (it_ss e₁) (it_ss e₂)) :
    ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
  let doFin := @tebFinishSw_congr Eff krate opaqueAdts fd ctx sglob dropOracle callOracle spec argCount initRes?
    Ω Ω₀ (.switchInt preReorg preRel armCerts defCerts armEnds? defEnd? joinState? armRels defRel) ss' cs' post xfR xfS it
    hpreOk hexPre env₁ env₂ hagree
  cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω₀ data.scrutinee with
  | none => rw [ho] at hcomp; cases hcomp
  | some p =>
    rcases p with ⟨vs, τs, Ω₁⟩; rw [ho] at hcomp
    cases τs <;> try (simp only at hcomp; cases hcomp; done)
    rename_i sc; cases sc <;> try (simp only at hcomp; cases hcomp; done)
    rename_i ity; dsimp only at hcomp
    split at hcomp
    · rename_i blkD hD
      simp only [Bool.and_eq_true] at hcomp
      have hltD : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hD
      obtain ⟨it_s, hexS, _, _⟩ := extractOperandITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω₀) ho
      rw [hexS] at hex; dsimp only at hex
      split at hex
      · rename_i blkD' hD'
        have heqD := Option.some.inj (hD.symm.trans hD'); subst heqD
        cases hexArms : evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
            Ω₁ data.branches branches armCerts armEnds? joinState? armRels post with
        | none => rw [hexArms] at hex; cases hex
        | some it_arms =>
          cases hexD : extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? defEnd? defRel post
              (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                Ω₁ blkD.statements defCerts) with
          | none => rw [hexArms, hexD] at hex; cases hex
          | some it_def =>
            rw [hexArms, hexD] at hex; dsimp only at hex
            have hArms := ih_int Ω₁ hcomp.1.2 hexArms
            refine doFin joinState? _ hcomp.1.1 hex ?_ ih_cont
            intro e₁ e₂ h0
            refine ITreeRel.bind
              (extractOperandITree?_congr ctx (fun _ _ => False) hexS h0.to_P)
              fun ⟨e₁', a₁⟩ ⟨e₂', a₂⟩ ⟨h1, ha, _⟩ => by
                subst ha
                cases carrierToScalarVal? ctx (.Integer ity) a₁ with
                | none => dsimp only; exact ITreeRel.ub _ _
                | some sv =>
                  dsimp only
                  cases sv.intVal? with
                  | none => dsimp only; exact ITreeRel.ub _ _
                  | some n =>
                    dsimp only
                    cases hfnd : it_arms.find? (fun p => p.1 == n) with
                    | none =>
                      dsimp only
                      exact extractArmWithJoinITree?_congr ctx hcomp.2 hexD
                        (fun p' it' hp' hex' e₁'' e₂'' h'' =>
                          ih_blk Ω₁ blkD defCerts p' hltD hp' hex' h'')
                        ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (.inl ht)⟩
                    | some pK =>
                      dsimp only
                      exact hArms pK (List.mem_of_find?_eq_some hfnd) _ _
                        ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (.inl ht)⟩
      · rename_i hno; cases (hD.symm.trans hno)
    · cases hcomp

private theorem tebEvalSwEnumSym_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {spec : SymOracleSpec} {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ : SymState} {data : SwitchData} {branches : List Block}
    {ss' : List Statement} {cs' : List SymStmtCert} {post : SymPost}
    {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {armCerts : List (List SymStmtCert)} {armEnds? : List (Option SymState)}
    {joinState? : Option SymState} {armRels : List (List StateRelStep)}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω preReorg with
      | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ preRel
      | none => false) = true)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω preReorg preRel = some (Ω₀, xfR, xfS))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂)
    (hcomp : (match data.scrutinee with
      | .Copy pl =>
        match dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
        | some (sp, Ω₁) =>
          if !dagPrep_checkPlaceBounds Ω₁ sp then false
          else match resolvePlace? Ω₁ sp 16 with
          | some h_scrut =>
            match h_scrut.read? Ω₁ with
            | some (.sym _ (.adt tyId _ _ _ _)) | some (.symB _ (.adt tyId _ _ _ _)) =>
              match expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
              | some enumBranches =>
                tebSwContCheck krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₀ ss' cs' post joinState? &&
                tebCheckSymEnumArmsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
                  Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post
              | none => false
            | _ => false
          | none => false
        | none => false
      | _ => false) = true)
    (hex : (match data.scrutinee with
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
                  tebFinishSwFn krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                    Ω₀ ss' cs' post xfR xfS joinState?
                    fun env => do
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
      | _ => none) = some it)
    (ih_enum : ∀ (Ω₁ : SymState) (enumBranches : List ExpandEnumBranch)
        {it_arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
          SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))},
        tebCheckSymEnumArmsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
          Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post = true →
        evalSymEnumArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
          Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post = some it_arms →
        (∀ br ∈ enumBranches, ∀ s t, tebStateHasTypedSym br.state s t = true → tebStateHasTypedSym Ω₁ s t = true ∨ (s, t) ∈ br.fields) →
        ∀ p ∈ it_arms, ∀ fieldVals e₁ e₂, EnvStateAgree Ω₁ e₁ e₂ →
          ITreeRel (SymExitValRel (tebJoinPost post joinState?)) (p.2 fieldVals e₁) (p.2 fieldVals e₂))
    (ih_cont : ∀ (Ω_j : SymState) {it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs' post = true →
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_j ss' cs' post = some it_ss →
      ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω_j e₁ e₂ → ITreeRel (SymExitValRel post) (it_ss e₁) (it_ss e₂)) :
    ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
  let doFin := @tebFinishSw_congr Eff krate opaqueAdts fd ctx sglob dropOracle callOracle spec argCount initRes?
    Ω Ω₀ (.switchEnumSym preReorg preRel armCerts armEnds? joinState? armRels) ss' cs' post xfR xfS it
    hpreOk hexPre env₁ env₂ hagree
  cases hscr : data.scrutinee with
  | Const _ | Move _ => simp [hscr] at hcomp
  | Copy pl =>
    simp only [hscr] at hcomp hex
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₀ pl with
    | none => simp [hp] at hcomp
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; simp only [hp] at hcomp
      cases hb : dagPrep_checkPlaceBounds Ω₁ sp with
      | false => simp [hb] at hcomp
      | true =>
        simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
        cases hres : resolvePlace? Ω₁ sp 16 with
        | none => simp [hres] at hcomp
        | some h_scrut =>
          simp only [hres] at hcomp
          cases hrd : h_scrut.read? Ω₁ with
          | none => simp [hrd] at hcomp
          | some vs =>
            cases vs with
            | sym σ tyA | symB σ tyA =>
              cases tyA with
              | adt tyId rs ts cs_adt trs =>
                simp only [hrd] at hcomp
                cases hexp : expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                | none => simp [hexp] at hcomp
                | some enumBranches =>
                  simp only [hexp, Bool.and_eq_true] at hcomp
                  obtain ⟨it_pl, hexPl, _, _⟩ := extractPlaceExprITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω₀) hp
                  simp only [hexPl, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    hres, hrd, hexp] at hex
                  cases hexArms : evalSymEnumArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount
                      initRes? Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds?
                      joinState? armRels post with
                  | none => simp [hexArms] at hex
                  | some it_arms =>
                    simp only [hexArms] at hex
                    have hArms := ih_enum Ω₁ enumBranches hcomp.2 hexArms
                      (fun br hbr s t ht => tebExpandSymEnum?_hasTypedSym hexp hbr ht)
                    have hInState : tebStateHasTypedSym Ω₁ σ (.adt tyId rs ts cs_adt trs) = true :=
                      tebSymHole_read?_hasTypedSym hrd (by simp [tebValHasTypedSym])
                    refine doFin joinState? _ hcomp.1 hex ?_ ih_cont
                    intro e₁ e₂ h0
                    refine ITreeRel.bind
                      (extractPlaceExprITree?_congr ctx (fun _ _ => False) hexPl h0.to_P)
                      fun e₁' e₂' h1 => by
                        have h1ag := h1.to_agree
                        have heqVal := h1ag.2.2 σ (.adt tyId rs ts cs_adt trs) hInState
                        rw [heqVal]
                        cases e₂'.vals σ (.adt tyId rs ts cs_adt trs) with
                        | none => exact ITreeRel.ub _ _
                        | some a_enum =>
                          dsimp only
                          cases ctx.adtCodec.unpackVariant? tyId rs ts cs_adt trs a_enum with
                          | none => dsimp only; exact ITreeRel.ub _ _
                          | some pUnp =>
                            rcases pUnp with ⟨_vid, d, ⟨fieldTys, tup⟩⟩
                            dsimp only
                            cases hfnd : it_arms.find? (fun p => p.1 == d) with
                            | none => dsimp only; exact ITreeRel.ub _ _
                            | some pArm =>
                              dsimp only
                              first
                              | exact hArms pArm (List.mem_of_find?_eq_some hfnd) (unpackRightProd ctx fieldTys tup) _ _ h1ag
                              | (cases hfe : enumBranches.find? (fun br => br.disc == d) with
                                 | none =>
                                   dsimp only
                                   exact hArms pArm (List.mem_of_find?_eq_some hfnd) (unpackRightProd ctx fieldTys tup) _ _ h1ag
                                 | some br =>
                                   dsimp only
                                   have hpk := tebPrePackAdtBacks_congr' ctx Ω₁.abs σ tyId rs ts cs_adt trs
                                     (some br.variantId) fieldTys tup br.fields h1ag.1 h1ag.2.1
                                   exact hArms pArm (List.mem_of_find?_eq_some hfnd) (unpackRightProd ctx fieldTys tup) _ _
                                     ⟨hpk.1, hpk.2.1, by rw [hpk.2.2.1, hpk.2.2.2]; exact h1ag.2.2⟩)
              | _ => simp [hrd] at hcomp
            | _ => simp [hrd] at hcomp

private theorem tebEvalLoop_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {spec : SymOracleSpec} {argCount : Nat} {initRes? : Option InitSymResult}
    {Ω Ω₀ : SymState} {body : Block} {ss' : List Statement} {cs' : List SymStmtCert} {post : SymPost}
    {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {invState : SymState} {initRel : List StateRelStep} {bodyCerts : List SymStmtCert} {brk0Join? : Option SymState}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω preReorg with
      | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ preRel
      | none => false) = true)
    (hexPre : extractPreITree? krate opaqueAdts ctx Ω preReorg preRel = some (Ω₀, xfR, xfS))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂)
    (hcomp : (tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₀ initRel &&
      match checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₀ initRel with
      | some Ω_i =>
        Ω_i.beq invState &&
        tebSwContCheck krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₀ ss' cs' post brk0Join? &&
        tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? invState body.statements bodyCerts
          ((tebJoinPost post brk0Join?).enterLoop invState)
      | none => false) = true)
    (hex : (match extractStateRelTraceITree? krate opaqueAdts ctx Ω₀ initRel with
      | none => none
      | some (Ω_i, xf_init) =>
        if !Ω_i.beq invState then none
        else
          let postLoop := tebJoinPost post brk0Join?
          match evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  invState body.statements bodyCerts (postLoop.enterLoop invState) with
          | none => none
          | some it_body =>
            tebFinishSwFn krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
              Ω₀ ss' cs' post xfR xfS brk0Join?
              fun env => do
                let env_inv ← xf_init env
                Aeneas.ITree.loop (fun env_cur => do
                  match ← it_body env_cur with
                  | .normal env' => pure (.inl env')
                  | .contLoop 0 env' => pure (.inl env')
                  | .brk 0 env' => pure (.inr (.normal env'))
                  | .brk (d + 1) env' => pure (.inr (.brk d env'))
                  | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
                  | .ret env' => pure (.inr (.ret env'))) env_inv) = some it)
    (ih_body : ∀ (Ω_i : SymState) (pLoop : SymPost)
        {it_body : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
        tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_i body.statements bodyCerts pLoop = true →
        evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_i body.statements bodyCerts pLoop = some it_body →
        ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω_i e₁ e₂ → ITreeRel (SymExitValRel pLoop) (it_body e₁) (it_body e₂))
    (ih_cont : ∀ (Ω_j : SymState) {it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
      tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs' post = true →
      evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_j ss' cs' post = some it_ss →
      ∀ {e₁ e₂ : SymExecEnv ctx}, EnvStateAgree Ω_j e₁ e₂ → ITreeRel (SymExitValRel post) (it_ss e₁) (it_ss e₂)) :
    ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
  let doFin := @tebFinishSw_congr Eff krate opaqueAdts fd ctx sglob dropOracle callOracle spec argCount initRes?
    Ω Ω₀ (.loop preReorg preRel invState initRel bodyCerts brk0Join?) ss' cs' post xfR xfS it
    hpreOk hexPre env₁ env₂ hagree
  dsimp only at hcomp hex
  simp only [Bool.and_eq_true] at hcomp
  rcases hcomp with ⟨hInitAgree, hRest⟩
  cases hrl2 : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₀ initRel with
  | none => rw [hrl2] at hRest; cases hRest
  | some Ω_i =>
    rw [hrl2] at hRest; simp only [Bool.and_eq_true] at hRest
    rcases hRest with ⟨⟨hInit, hCont⟩, hBody⟩
    have heqI : invState = Ω_i := (SymState.beq_sound hInit).symm; subst invState
    cases hexI : extractStateRelTraceITree? krate opaqueAdts ctx Ω₀ initRel with
    | none => rw [hexI] at hex; cases hex
    | some pI =>
      rcases pI with ⟨Ω_i', xf_init⟩; rw [hexI] at hex; dsimp only at hex
      split at hex <;> try contradiction
      rename_i hbi'
      have hbi'' : Ω_i'.beq Ω_i = true := by simpa using hbi'
      have heqI' : Ω_i' = Ω_i := SymState.beq_sound hbi''; subst Ω_i'
      split at hex
      · cases hex
      · rename_i it_body hexB
        let postLoop := tebJoinPost post brk0Join?
        have hLoopBody : ∀ e₁ e₂, EnvStateAgree Ω_i e₁ e₂ →
            ITreeRel (SymExitValRel postLoop)
              (Aeneas.ITree.loop (fun env_cur => do
                match ← it_body env_cur with
                | .normal env' => pure (.inl env')
                | .contLoop 0 env' => pure (.inl env')
                | .brk 0 env' => pure (.inr (.normal env'))
                | .brk (d + 1) env' => pure (.inr (.brk d env'))
                | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
                | .ret env' => pure (.inr (.ret env'))) e₁)
              (Aeneas.ITree.loop (fun env_cur => do
                match ← it_body env_cur with
                | .normal env' => pure (.inl env')
                | .contLoop 0 env' => pure (.inl env')
                | .brk 0 env' => pure (.inr (.normal env'))
                | .brk (d + 1) env' => pure (.inr (.brk d env'))
                | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
                | .ret env' => pure (.inr (.ret env'))) e₂) := fun e₁ e₂ h0 => by
          refine tebITreeRel_loop (EnvStateAgree Ω_i) (SymExitValRel postLoop) (fun a₁ a₂ ha => ?_) h0
          refine ITreeRel.bind
            (ih_body Ω_i (postLoop.enterLoop Ω_i) hBody hexB ha)
            fun x y hxy => ?_
          cases x with
          | normal ex₁ =>
            cases y with
            | normal ex₂ =>
              rcases hxy with ⟨Ω₂, hget, h1⟩
              simp only [SymPost.get_enterLoop_normal, Option.some.injEq] at hget; subst hget
              exact ITreeRel.pure (R := tebSumRel _ _) h1
            | _ => simp [SymExitValRel] at hxy
          | brk d₁ ex₁ =>
            cases y with
            | brk d₂ ex₂ =>
              rcases hxy with ⟨rfl, Ω₂, hget, h1⟩
              cases d₁ with
              | zero =>
                simp only [SymPost.get_enterLoop_brk_zero] at hget
                exact ITreeRel.pure (R := tebSumRel _ _) ⟨Ω₂, hget, h1⟩
              | succ d' =>
                simp only [SymPost.get_enterLoop_brk_succ] at hget
                exact ITreeRel.pure (R := tebSumRel _ _) ⟨rfl, Ω₂, hget, h1⟩
            | _ => simp [SymExitValRel] at hxy
          | contLoop d₁ ex₁ =>
            cases y with
            | contLoop d₂ ex₂ =>
              rcases hxy with ⟨rfl, Ω₂, hget, h1⟩
              cases d₁ with
              | zero =>
                simp only [SymPost.get_enterLoop_cont_zero, Option.some.injEq] at hget; subst hget
                exact ITreeRel.pure (R := tebSumRel _ _) h1
              | succ d' =>
                simp only [SymPost.get_enterLoop_cont_succ] at hget
                exact ITreeRel.pure (R := tebSumRel _ _) ⟨rfl, Ω₂, hget, h1⟩
            | _ => simp [SymExitValRel] at hxy
          | ret ex₁ =>
            cases y with
            | ret ex₂ =>
              rcases hxy with ⟨Ω₂, hget, h1⟩
              exact ITreeRel.pure (R := tebSumRel _ _) ⟨Ω₂, hget, h1⟩
            | _ => simp [SymExitValRel] at hxy
        refine doFin brk0Join? _ hCont hex ?_ ih_cont
        intro e₁ e₂ h0
        exact ITreeRel.bind
          (extractStateRelTraceITree?_congr ctx hInitAgree hexI h0)
          fun e₁' e₂' h1 => hLoopBody e₁' e₂' h1

mutual
  theorem evalSymStmtsITree?_congr {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (sglob : StaticGlobalSig Eff krate fd ctx)
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      {spec : SymOracleSpec}
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (Ω : SymState) (ss : List Statement) (cs : List SymStmtCert) (post : SymPost)
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hcomp : tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω ss cs post = true)
      (hex : evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω ss cs post = some it)
      {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂) :
      ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
    cases hss : ss with
    | nil =>
      rw [hss] at hcomp hex
      cases cs with
      | cons _ _ => simp [tebCheckSymStmtsCompat?] at hcomp
      | nil =>
        simp only [tebCheckSymStmtsCompat?] at hcomp
        simp only [evalSymStmtsITree?] at hex
        cases hnorm : post.normal? with
        | none => simp [hnorm] at hcomp
        | some Ω_tgt =>
          simp only [hnorm] at hcomp hex
          have heq := SymState.beq_sound hcomp; subst heq
          simp only [hcomp, ↓reduceIte, Option.some.injEq] at hex; subst hex
          exact ITreeRel.pure ⟨Ω, hnorm, hagree⟩
    | cons s ss' =>
      have hss_lt : sizeOf ss' < sizeOf ss := by rw [hss]; simp +arith
      rw [hss] at hcomp hex
      cases cs with
      | nil => simp [tebCheckSymStmtsCompat?] at hcomp
      | cons c cs' =>
        rw [tebCheckSymStmtsCompat?.eq_def] at hcomp; dsimp only at hcomp
        cases hre : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf c) with
        | none => simp [tebCheckPreRelAgree?, hre] at hcomp
        | some Ω₁ =>
          simp only [tebCheckPreRelAgree?, hre] at hcomp
          cases hag : tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ (tebPreRelOf c) with
          | false => simp [hag] at hcomp
          | true =>
            simp only [hag, ↓reduceIte] at hcomp
            cases hrl : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₁ (tebPreRelOf c) with
            | none => rw [hrl] at hcomp; cases hcomp
            | some Ω₀ =>
              rw [hrl] at hcomp; dsimp only at hcomp
              rw [evalSymStmtsITree?.eq_def] at hex; dsimp only at hex
              cases hexPre : extractPreITree? krate opaqueAdts ctx Ω (tebPreReorgOf c) (tebPreRelOf c) with
              | none => rw [hexPre] at hex; cases hex
              | some preP =>
                rcases preP with ⟨Ω₀', xfR, xfS⟩; rw [hexPre] at hex; dsimp only at hex
                have hpre_eq : Ω₀ = Ω₀' := by
                  dsimp only [extractPreITree?] at hexPre
                  obtain ⟨xfR', hrR, _, _⟩ := extractReorgTraceITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω) hre
                  obtain ⟨xfS', hrS, _, _⟩ := extractStateRelTraceITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω₁) hrl
                  simp [hrR, hrS] at hexPre; exact hexPre.1
                subst hpre_eq
                have hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf c) with
                    | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ (tebPreRelOf c)
                    | none => false) = true := by
                  rw [hre]; exact hag
                have wrapPre : ∀ {it_inner : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))},
                    (∀ e₁ e₂, EnvStateAgree Ω₀ e₁ e₂ → ITreeRel (SymExitValRel post) (it_inner e₁) (it_inner e₂)) →
                    ITreeRel (SymExitValRel post)
                      (xfR env₁ >>= fun env₁' => xfS env₁' >>= it_inner)
                      (xfR env₂ >>= fun env₂' => xfS env₂' >>= it_inner) := fun hinner =>
                  extractPreITree?_congr ctx hpreOk hexPre hagree hinner
                have doStraight : ∀ (postRel : List StateRelStep)
                    (hcallOutNoPat : ∀ c' dest' uw' info', s = .Call c' dest' uw' → spec.callSig? c'.func = some info' →
                      tebSymTyHasNoPattern info'.sig.output = true),
                    (match dagPrep_checkStraightStep? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s with
                     | some Ω_mid =>
                       tebStaticLoansMonoB Ω₀ Ω_mid &&
                       tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω_mid postRel &&
                       match checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω_mid postRel with
                       | some Ω_fin =>
                         tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_fin ss' cs' post
                       | none => false
                     | none => false) = true →
                    (match extractStraightStepITree? krate opaqueAdts ctx dropOracle callOracle spec argCount Ω₀ s postRel with
                     | none => none
                     | some (Ω_fin, it_s) =>
                       (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                         Ω_fin ss' cs' post).map fun it_ss =>
                         fun env => xfR env >>= fun env₁ => xfS env₁ >>= fun env => do
                           match ← it_s env with
                           | .normal env' => it_ss env'
                           | .brk d env' => pure (.brk d env')
                           | .contLoop d env' => pure (.contLoop d env')
                           | .ret env' => pure (.ret env')) = some it →
                    ITreeRel (SymExitValRel post) (it env₁) (it env₂) := by
                  intro postRel hcallOutNoPat hst0 hex0
                  cases hst : dagPrep_checkStraightStep? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω₀ s with
                  | none => rw [hst] at hst0; cases hst0
                  | some Ω_mid =>
                    rw [hst] at hst0; simp only [Bool.and_eq_true] at hst0
                    cases hrl2 : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω_mid postRel with
                    | none => rw [hrl2] at hst0; simp at hst0
                    | some Ω_fin =>
                      rw [hrl2] at hst0
                      have halEmpty : SymPostAlive { normal? := none, ret? := none, brk := fun _ => none, cont := fun _ => none } := by
                        intro o _ ho; cases o <;> simp [SymPost.get] at ho
                      obtain ⟨_, it_s', hexSt', _⟩ := extractStraightStepITree?_sound dropOracle callOracle
                        hdrop hcall (StaticGlobalSig.empty_valid ctx Ω₀) halEmpty hst hst0.1.1 hrl2
                      rw [hexSt'] at hex0; dsimp only at hex0
                      simp only [Option.map_eq_some_iff] at hex0
                      rcases hex0 with ⟨it_ss, hexSS, rfl⟩
                      refine wrapPre fun e₁ e₂ h0 => ?_
                      refine ITreeRel.bind
                        (extractStraightStepITree?_congr ctx dropOracle callOracle hcall post hst hst0.1.1 hst0.1.2 hrl2
                          hcallOutNoPat hexSt' h0)
                        fun x y hxy => ?_
                      cases x <;> cases y <;> simp only [SymExitValRel] at hxy <;> try exact False.elim hxy
                      · rcases hxy with ⟨Ω₂, hget, h1⟩
                        simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hget; subst hget
                        exact evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall Ω_fin ss' cs' post hst0.2 hexSS h1
                      · rcases hxy with ⟨rfl, Ω₂, hget, h1⟩
                        exact ITreeRel.pure ⟨rfl, Ω₂, hget, h1⟩
                      · rcases hxy with ⟨rfl, Ω₂, hget, h1⟩
                        exact ITreeRel.pure ⟨rfl, Ω₂, hget, h1⟩
                      · rcases hxy with ⟨Ω₂, hget, h1⟩
                        exact ITreeRel.pure ⟨Ω₂, hget, h1⟩
                cases s with
                | Assign tmpPl rv =>
                  cases c with
                  | shallowBoxDrop _ _ =>
                    cases rv <;> try (dsimp only at hcomp; cases hcomp; done)
                    rename_i bPl bk; cases bk <;> try (dsimp only at hcomp; cases hcomp; done)
                    cases ss' <;> try (dsimp only at hcomp; cases hcomp; done)
                    rename_i s₂ rest; cases s₂ <;> try (dsimp only at hcomp; cases hcomp; done)
                    rename_i cCall destPl uw; dsimp only at hcomp hex
                    have hrest_lt : sizeOf rest < sizeOf ss := by rw [hss]; simp +arith
                    cases hsh : tebCheckShallowBoxDrop? krate opaqueAdts ctx.aliasFuel Ω₀ tmpPl bPl destPl cCall with
                    | none => rw [hsh] at hcomp; cases hcomp
                    | some Ω₃ =>
                      rw [hsh] at hcomp
                      cases hexSh : extractShallowBoxDropITree? krate opaqueAdts ctx Ω₀ tmpPl bPl destPl cCall with
                      | none => rw [hexSh] at hex; cases hex
                      | some shP =>
                        rcases shP with ⟨Ω₃', it_b, it_tmp, it_dest⟩; rw [hexSh] at hex
                        have hshEq : Ω₃ = Ω₃' := by
                          obtain ⟨_, _, _, hexSh', _⟩ := extractShallowBoxDropITree?_sound (argCount := argCount) (uw := uw) (rest := []) (post := SymPost.ofNormal Ω₃)
                            { isNoopDrop := fun _ _ => true, dropItree := fun _ _ _ => pure () } (fun _ => none)
                            (StaticGlobalSig.empty_valid ctx Ω₀) hsh (fun _ => .nil rfl)
                          rw [hexSh] at hexSh'; injection hexSh' with h; exact (Prod.mk.inj h).1.symm
                        subst hshEq
                        simp only [Option.map_eq_some_iff] at hex
                        rcases hex with ⟨it_rest, hexRest, rfl⟩
                        refine wrapPre fun e₁ e₂ h0 => ?_
                        rw [teb_bind_assoc3, teb_bind_assoc3]
                        exact ITreeRel.bind (extractShallowBoxDropITree?_congr ctx hexSh h0) fun e₁' e₂' h1 =>
                          evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall Ω₃ rest cs' post hcomp hexRest h1
                  | plain _ _ postRel =>
                    dsimp only at hcomp hex
                    exact doStraight postRel (fun _ _ _ _ hc _ => by cases hc) hcomp hex
                  | _ => cases hcomp
                | SetDiscriminant _ _ | StorageLive _ | StorageDead _
                | PlaceMention _ | Drop _ _ _ _ | Assert _ _ | Call _ _ _ | Nop =>
                  simp only [Bool.and_eq_true] at hcomp
                  rcases hcomp with ⟨hcallPat, hcomp⟩
                  cases c with
                  | plain _ _ postRel =>
                    dsimp only at hcomp hex
                    exact doStraight postRel (fun c' _ _ info' hs hsig => by
                      cases hs <;> simpa [hsig] using hcallPat) hcomp hex
                  | _ => cases hcomp
                | Return =>
                  dsimp only at hcomp hex
                  cases hcs : cs'.isEmpty with
                  | false => simp [hcs] at hcomp
                  | true =>
                    simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp hex
                    cases c with
                    | plain preReorg preRel postRel =>
                      simp only [Bool.and_eq_true] at hcomp
                      rcases hcomp with ⟨hrelAgree, hchk⟩
                      rw [checkSymStmts?.eq_def] at hchk; dsimp only at hchk
                      split at hchk
                      · cases hchk
                      · rename_i Ω₀'' hsome2
                        have hsome2' : tebRunPre? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf (.plain preReorg preRel postRel)) (tebPreRelOf (.plain preReorg preRel postRel)) = some Ω₀'' := hsome2
                        have hpre_dp : tebRunPre? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf (.plain preReorg preRel postRel)) (tebPreRelOf (.plain preReorg preRel postRel)) = some Ω₀ := by
                          simp [tebRunPre?, hre, hrl]
                        have heq2 := Option.some.inj (hpre_dp.symm.trans hsome2'); subst heq2
                        cases h0 : Ω₀.getLocal? 0 with
                        | none => simp [h0] at hchk
                        | some sl =>
                          cases sl with
                          | dead _ => simp [h0] at hchk
                          | live v_ret =>
                            cases hrp : post.ret? with
                            | none => simp [h0, hrp] at hchk
                            | some Ω_end =>
                              simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, hrp,
                                Bool.and_eq_true] at hchk
                              cases hrl2 : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₀ postRel with
                              | none => simp [hrl2] at hchk
                              | some Ω' =>
                                simp only [hrl2] at hchk
                                have heqEnd := SymState.beq_sound hchk.2; subst heqEnd
                                simp only [h0, hrp, hchk.1, ↓reduceIte] at hex
                                cases hexRel : extractStateRelTraceITree? krate opaqueAdts ctx Ω₀ postRel with
                                | none => simp [hexRel] at hex
                                | some pRel =>
                                  rcases pRel with ⟨Ω'₁, xf⟩; simp only [hexRel] at hex
                                  split at hex <;> try contradiction
                                  rename_i hbeq'
                                  have heqEnd1 := SymState.beq_sound hbeq'; subst heqEnd1
                                  simp only [Option.some.injEq] at hex; subst hex
                                  refine wrapPre fun e₁ e₂ h0ag => ?_
                                  dsimp only [tebWrapPostWeaken]
                                  rw [_root_.LawfulMonad.pure_bind, _root_.LawfulMonad.pure_bind]; dsimp only
                                  refine ITreeRel.bind (extractStateRelTraceITree?_congr ctx hrelAgree hexRel h0ag) fun e₁' e₂' h1ag => ?_
                                  exact ITreeRel.pure ⟨_, hrp, h1ag⟩
                    | retPrep preReorg preRel prepFuel =>
                      cases hinitR : initRes? with
                      | none => simp [hinitR] at hcomp
                      | some initRes =>
                        cases hrp : post.ret? with
                        | none => simp [hinitR, hrp] at hcomp
                        | some Ω_end =>
                          simp only [hinitR, hrp] at hcomp hex
                          cases hpr : prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel with
                          | none => rw [hpr] at hcomp; simp at hcomp
                          | some prepRes =>
                            rw [hpr] at hcomp hex; simp only [Bool.and_eq_true] at hcomp
                            rcases hcomp with ⟨⟨hbe, hrelAgree⟩, hchk⟩
                            have heEnd := SymState.beq_sound hbe; subst heEnd
                            simp only [hbe, ↓reduceIte] at hex
                            rw [checkSymStmts?.eq_def] at hchk; dsimp only at hchk
                            split at hchk
                            · cases hchk
                            · rename_i Ω₀'' hsome2
                              have hsome2' : tebRunPre? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf (.retPrep preReorg preRel prepFuel)) (tebPreRelOf (.retPrep preReorg preRel prepFuel)) = some Ω₀'' := hsome2
                              have hpre_dp : tebRunPre? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf (.retPrep preReorg preRel prepFuel)) (tebPreRelOf (.retPrep preReorg preRel prepFuel)) = some Ω₀ := by
                                simp [tebRunPre?, hre, hrl]
                              have heq2 := Option.some.inj (hpre_dp.symm.trans hsome2'); subst heq2
                              simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                hrp, hpr, hbe, Bool.true_and, Bool.and_eq_true] at hchk
                              rcases hchk with ⟨⟨hre2, hloc⟩, hsr⟩
                              cases hrr : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω₀ prepRes.reorgTrace with
                              | none => simp [hrr] at hre2
                              | some m =>
                                simp only [hrr] at hre2; have heM := SymState.beq_sound hre2; subst heM
                                cases hl0 : prepRes.midState.getLocal? 0 with
                                | none => simp [hl0] at hloc
                                | some sl =>
                                  cases sl with
                                  | dead _ => simp [hl0] at hloc
                                  | live v_ret =>
                                    simp only [hl0] at hloc
                                    cases hsrt : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel prepRes.midState prepRes.stateRelTrace with
                                    | none => simp [hsrt] at hsr
                                    | some e =>
                                      simp only [hsrt] at hsr; have heE := SymState.beq_sound hsr; subst heE
                                      cases hexR2 : extractReorgTraceITree? krate opaqueAdts ctx Ω₀ prepRes.reorgTrace with
                                      | none => rw [hexR2] at hex; cases hex
                                      | some pR2 =>
                                        rcases pR2 with ⟨m₁, xfR2⟩; rw [hexR2] at hex; dsimp only at hex
                                        split at hex <;> try contradiction
                                        rename_i hbm
                                        have heM1 := SymState.beq_sound hbm; subst heM1
                                        simp only [hl0, hloc, ↓reduceIte] at hex
                                        cases hexS2 : extractStateRelTraceITree? krate opaqueAdts ctx prepRes.midState prepRes.stateRelTrace with
                                        | none => rw [hexS2] at hex; cases hex
                                        | some pS2 =>
                                          rcases pS2 with ⟨e₁, xfS2⟩; rw [hexS2] at hex; dsimp only at hex
                                          split at hex <;> try contradiction
                                          rename_i hbe2
                                          have heE1 := SymState.beq_sound hbe2; subst heE1
                                          simp only [Option.some.injEq] at hex; subst hex
                                          refine wrapPre fun e₀₁ e₀₂ h0ag => ?_
                                          refine ITreeRel.bind (extractReorgTraceITree?_congr ctx hexR2 h0ag) fun e₁' e₂' h1ag => ?_
                                          dsimp only [tebWrapPostWeaken]
                                          rw [_root_.LawfulMonad.pure_bind, _root_.LawfulMonad.pure_bind]; dsimp only
                                          refine ITreeRel.bind (extractStateRelTraceITree?_congr ctx hrelAgree hexS2 h1ag) fun e₁'' e₂'' h2ag => ?_
                                          exact ITreeRel.pure ⟨_, hrp, h2ag⟩
                    | _ => cases hcomp
                | Break d =>
                  dsimp only at hcomp hex
                  cases c with
                  | plain preReorg preRel postRel =>
                    cases postRel with
                    | cons _ _ => cases hex
                    | nil =>
                      rw [checkSymStmts?.eq_def] at hcomp; dsimp only at hcomp
                      split at hcomp
                      · cases hcomp
                      · rename_i Ω₀'' hsome2
                        have hpre_dp : tebRunPre? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf (.plain preReorg preRel [])) (tebPreRelOf (.plain preReorg preRel [])) = some Ω₀ := by
                          simp [tebRunPre?, hre, hrl]
                        have heq2 := Option.some.inj (hpre_dp.symm.trans hsome2); subst heq2
                        cases hb : post.brk d with
                        | none => simp [hb] at hcomp
                        | some Ω_b =>
                          simp only [hb] at hcomp hex
                          have heqB := SymState.beq_sound hcomp; subst heqB
                          simp only [hcomp, ↓reduceIte, Option.some.injEq] at hex; subst hex
                          exact wrapPre fun e₁ e₂ h0ag => ITreeRel.pure ⟨rfl, Ω₀, hb, h0ag⟩
                  | _ => cases hex
                | Continue d =>
                  dsimp only at hcomp hex
                  cases c with
                  | plain preReorg preRel postRel =>
                    cases postRel with
                    | cons _ _ => cases hex
                    | nil =>
                      rw [checkSymStmts?.eq_def] at hcomp; dsimp only at hcomp
                      split at hcomp
                      · cases hcomp
                      · rename_i Ω₀'' hsome2
                        have hpre_dp : tebRunPre? krate opaqueAdts ctx.aliasFuel Ω (tebPreReorgOf (.plain preReorg preRel [])) (tebPreRelOf (.plain preReorg preRel [])) = some Ω₀ := by
                          simp [tebRunPre?, hre, hrl]
                        have heq2 := Option.some.inj (hpre_dp.symm.trans hsome2); subst heq2
                        cases hc : post.cont d with
                        | none => simp [hc] at hcomp
                        | some Ω_c =>
                          simp only [hc] at hcomp hex
                          have heqC := SymState.beq_sound hcomp; subst heqC
                          simp only [hcomp, ↓reduceIte, Option.some.injEq] at hex; subst hex
                          exact wrapPre fun e₁ e₂ h0ag => ITreeRel.pure ⟨rfl, Ω₀, hc, h0ag⟩
                  | _ => cases hex
                | Panic _ _ | UnwindTerminate _ | UnwindResume | UndefinedBehavior | Unsupported _ =>
                  dsimp only at hcomp hex
                  cases c with
                  | plain _ _ postRel =>
                    cases postRel with
                    | cons _ _ => cases hex
                    | nil =>
                      simp only [Option.some.injEq] at hex; subst hex
                      exact wrapPre fun _ _ _ => by first | exact ITreeRel.panic _ | exact ITreeRel.ub _ _
                  | _ => cases hex
                | Switch data branches =>
                  have hsw_lt : 1 + sizeOf data + sizeOf branches < sizeOf ss := by rw [hss]; simp +arith
                  have : sizeOf branches < sizeOf ss := by omega
                  have ih_blk := fun (Ω₁ : SymState) (blk : Block) (ac : List SymStmtCert) (p' : SymPost)
                      {it' : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
                      (hlt : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches)
                      (hp' : tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω₁ blk.statements ac p' = true)
                      (hex' : evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω₁ blk.statements ac p' = some it')
                      {e₁ e₂ : SymExecEnv ctx} (h0 : EnvStateAgree Ω₁ e₁ e₂) =>
                    have : sizeOf blk.statements < sizeOf ss := Nat.lt_trans hlt hsw_lt
                    evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall Ω₁ blk.statements ac p' hp' hex' h0
                  have ih_cont := fun (Ω_j : SymState)
                      {it_ss : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
                      (hc : tebCheckSymStmtsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes? Ω_j ss' cs' post = true)
                      (hexSS : evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes? Ω_j ss' cs' post = some it_ss)
                      {e₁ e₂ : SymExecEnv ctx} (h0 : EnvStateAgree Ω_j e₁ e₂) =>
                    evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall Ω_j ss' cs' post hc hexSS h0
                  cases c with
                  | switchConcrete preReorg preRel armCerts armEnd? joinState? joinRel =>
                    dsimp only at hcomp hex
                    exact tebEvalSwConcrete_congr ctx sglob dropOracle callOracle hpreOk hexPre hagree
                      hcomp hex ih_blk ih_cont
                  | switchSym preReorg preRel tCerts fCerts tEnd? fEnd? joinState? tRel fRel =>
                    dsimp only at hcomp hex
                    exact tebEvalSwSym_congr ctx sglob dropOracle callOracle hpreOk hexPre hagree
                      hcomp hex ih_blk ih_cont
                  | switchInt preReorg preRel armCerts defCerts armEnds? defEnd? joinState? armRels defRel =>
                    dsimp only at hcomp hex
                    exact tebEvalSwInt_congr ctx sglob dropOracle callOracle hpreOk hexPre hagree
                      hcomp hex ih_blk
                      (fun Ω₁ => evalSymIntArmsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                        Ω₁ data.branches branches armCerts armEnds? joinState? armRels post)
                      ih_cont
                  | switchEnumSym preReorg preRel armCerts armEnds? joinState? armRels =>
                    dsimp only at hcomp hex
                    exact tebEvalSwEnumSym_congr ctx sglob dropOracle callOracle hpreOk hexPre hagree
                      hcomp hex
                      (fun Ω₁ enumBranches => evalSymEnumArmsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                        Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post)
                      ih_cont
                  | _ => cases hcomp
                | Loop body =>
                  have hltB : sizeOf body.statements < 1 + sizeOf body := teb_sizeOf_loop_lt_stmt body
                  have hlp_lt : 1 + sizeOf body < sizeOf ss := by rw [hss]; simp +arith
                  have : sizeOf body.statements < sizeOf ss := Nat.lt_trans hltB hlp_lt
                  cases c with
                  | loop preReorg preRel invState initRel bodyCerts brk0Join? =>
                    dsimp only at hcomp hex
                    exact tebEvalLoop_congr ctx sglob dropOracle callOracle hpreOk hexPre hagree
                      hcomp hex
                      (fun Ω_i pLoop {it_body} hB hexB {e₁ e₂} h0 =>
                        evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                          Ω_i body.statements bodyCerts pLoop hB hexB h0)
                      (fun Ω_j {it_ss} hc hexSS {e₁ e₂} h0 =>
                        evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                          Ω_j ss' cs' post hc hexSS h0)
                  | _ => cases hcomp
  termination_by (sizeOf ss, 0)
  decreasing_by
    all_goals (simp_wf; exact Prod.Lex.left _ _ (by omega))

  theorem evalSymIntArmsITree?_congr {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (sglob : StaticGlobalSig Eff krate fd ctx)
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      {spec : SymOracleSpec}
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (Ω₁ : SymState) (rem : List (ConstExpr × Nat)) (allBranches : List Block)
      (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      {it_arms : List (Int × (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hcomp : tebCheckSymIntArmsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
        Ω₁ rem allBranches armCerts armEnds? joinState? armRels post = true)
      (hex : evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
        Ω₁ rem allBranches armCerts armEnds? joinState? armRels post = some it_arms) :
      ∀ p ∈ it_arms, ∀ e₁ e₂, EnvStateAgree Ω₁ e₁ e₂ →
        ITreeRel (SymExitValRel (tebJoinPost post joinState?)) (p.2 e₁) (p.2 e₂) := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at hcomp hex
      cases armCerts <;> cases armEnds? <;> cases armRels <;>
        simp [tebCheckSymIntArmsCompat?, evalSymIntArmsITree?] at hcomp hex
      subst hex; intro _ hc; cases hc
    | cons hd rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at hcomp hex
      rcases hd with ⟨c, brIdx⟩
      cases armCerts with
      | nil => rw [tebCheckSymIntArmsCompat?.eq_def] at hcomp; dsimp only at hcomp; cases hcomp
      | cons ac acs =>
        cases armEnds? with
        | nil => rw [tebCheckSymIntArmsCompat?.eq_def] at hcomp; dsimp only at hcomp; cases hcomp
        | cons ae aes =>
          cases armRels with
          | nil => rw [tebCheckSymIntArmsCompat?.eq_def] at hcomp; dsimp only at hcomp; cases hcomp
          | cons ar ars =>
            rw [tebCheckSymIntArmsCompat?.eq_def] at hcomp; dsimp only at hcomp
            rw [evalSymIntArmsITree?.eq_def] at hex; dsimp only at hex
            split at hcomp <;> try cases hcomp
            rename_i k blk hk hblk
            simp only [Bool.and_eq_true] at hcomp
            have : sizeOf blk.statements < sizeOf allBranches := by
              have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
            split at hex <;> try cases hex
            rename_i k₁ blk₁ hk₁ hblk₁
            have heqK := Option.some.inj (hk.symm.trans hk₁); subst heqK
            have heqB := Option.some.inj (hblk.symm.trans hblk₁); subst heqB
            cases hexK : extractArmWithJoinITree? krate opaqueAdts ctx Ω₁ joinState? ae ar post
                (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  Ω₁ blk.statements ac) with
            | none => rw [hexK] at hex; cases hex
            | some it_k =>
              cases hexR : evalSymIntArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                  Ω₁ rest allBranches acs aes joinState? ars post with
              | none => rw [hexK, hexR] at hex; cases hex
              | some restArms =>
                rw [hexK, hexR] at hex; simp only [Option.some.injEq] at hex; subst hex
                intro p hm e₁ e₂ hagree
                rcases List.mem_cons.mp hm with rfl | htl
                · exact extractArmWithJoinITree?_congr ctx hcomp.1 hexK
                    (fun p' it' hp' hex' e₁' e₂' h' =>
                      evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                        Ω₁ blk.statements ac p' hp' hex' h')
                    hagree
                · exact evalSymIntArmsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                    Ω₁ rest allBranches acs aes joinState? ars post hcomp.2 hexR p htl e₁ e₂ hagree
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))

  theorem evalSymEnumArmsITree?_congr {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (sglob : StaticGlobalSig Eff krate fd ctx)
      (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
      {spec : SymOracleSpec}
      (hdrop : ∀ fp ty, dropOracle.isNoopDrop fp ty = spec.isNoopDrop fp ty)
      (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
      {argCount : Nat} {initRes? : Option InitSymResult}
      (Ω₁ : SymState) (rem : List ExpandEnumBranch) (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List Block) (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost)
      {it_arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hcomp : tebCheckSymEnumArmsCompat? krate opaqueAdts ctx.aliasFuel fd spec argCount initRes?
        Ω₁ rem dataBranches fallback allBranches armCerts armEnds? joinState? armRels post = true)
      (hex : evalSymEnumArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
        Ω₁ rem dataBranches fallback allBranches armCerts armEnds? joinState? armRels post = some it_arms)
      (hFields : ∀ br ∈ rem, ∀ s t, tebStateHasTypedSym br.state s t = true → tebStateHasTypedSym Ω₁ s t = true ∨ (s, t) ∈ br.fields) :
      ∀ p ∈ it_arms, ∀ fieldVals e₁ e₂, EnvStateAgree Ω₁ e₁ e₂ →
        ITreeRel (SymExitValRel (tebJoinPost post joinState?))
          (p.2 fieldVals e₁) (p.2 fieldVals e₂) := by
    cases hrem : rem with
    | nil =>
      rw [hrem] at hcomp hex
      cases armCerts <;> cases armEnds? <;> cases armRels <;>
        simp [tebCheckSymEnumArmsCompat?, evalSymEnumArmsITree?] at hcomp hex
      subst hex; intro _ hc; cases hc
    | cons br rest =>
      have hrem_lt : sizeOf rest < sizeOf rem := by rw [hrem]; simp +arith
      rw [hrem] at hcomp hex hFields
      cases armCerts with
      | nil => rw [tebCheckSymEnumArmsCompat?.eq_def] at hcomp; dsimp only at hcomp; cases hcomp
      | cons ac acs =>
        cases armEnds? with
        | nil => rw [tebCheckSymEnumArmsCompat?.eq_def] at hcomp; dsimp only at hcomp; cases hcomp
        | cons ae aes =>
          cases armRels with
          | nil => rw [tebCheckSymEnumArmsCompat?.eq_def] at hcomp; dsimp only at hcomp; cases hcomp
          | cons ar ars =>
            rw [tebCheckSymEnumArmsCompat?.eq_def] at hcomp; dsimp only at hcomp
            rw [evalSymEnumArmsITree?.eq_def] at hex; dsimp only at hex
            split at hcomp
            · rename_i blk hblk
              simp only [Bool.and_eq_true] at hcomp
              have : sizeOf blk.statements < sizeOf allBranches := by
                have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
              split at hex
              · rename_i blk₁ hblk₁
                have heq := Option.some.inj (hblk.symm.trans hblk₁); subst heq
                simp only [hcomp.1.1, ↓reduceIte] at hex
                cases hexBr : extractArmWithJoinITree? krate opaqueAdts ctx br.state joinState? ae ar post
                    (evalSymStmtsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                      br.state blk.statements ac) with
                | none => rw [hexBr] at hex; cases hex
                | some it_br =>
                  cases hexR : evalSymEnumArmsITree? krate opaqueAdts ctx sglob dropOracle callOracle spec argCount initRes?
                      Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post with
                  | none => rw [hexBr, hexR] at hex; cases hex
                  | some restArms =>
                    rw [hexBr, hexR] at hex; simp only [Option.some.injEq] at hex; subst hex
                    intro p hm fieldVals e₁ e₂ hagree
                    rcases List.mem_cons.mp hm with rfl | htl
                    · dsimp only
                      cases hb1 : bindSymPairsTyped? ctx br.fields fieldVals e₁.vals with
                      | none =>
                        have hb2None : bindSymPairsTyped? ctx br.fields fieldVals e₂.vals = none := by
                          by_cases h2 : (bindSymPairsTyped? ctx br.fields fieldVals e₂.vals).isSome = true
                          · have h1 := (tebBindSymPairsTyped?_isSome_iff' ctx br.fields fieldVals e₁.vals e₂.vals).mpr h2
                            rw [hb1] at h1; cases h1
                          · exact Option.not_isSome_iff_eq_none.mp (by simpa using h2)
                        rw [hb2None]; exact ITreeRel.ub _ _
                      | some Γ₁' =>
                        have hb2Some : (bindSymPairsTyped? ctx br.fields fieldVals e₂.vals).isSome = true :=
                          (tebBindSymPairsTyped?_isSome_iff' ctx br.fields fieldVals e₁.vals e₂.vals).mp (by simp [hb1])
                        cases hb2 : bindSymPairsTyped? ctx br.fields fieldVals e₂.vals with
                        | none => rw [hb2] at hb2Some; cases hb2Some
                        | some Γ₂' =>
                          have hpred := bindSymPairsTyped?_congr ctx (fun s t => tebStateHasTypedSym Ω₁ s t = true) hagree.2.2 _ _ hb1 hb2
                          have hbrAgree : EnvStateAgree br.state (e₁.withVals (fun _ => Γ₁')) (e₂.withVals (fun _ => Γ₂')) :=
                            ⟨hagree.1, hagree.2.1, fun s t ht => hpred s t (hFields br (.head _) s t ht)⟩
                          exact extractArmWithJoinITree?_congr ctx hcomp.1.2 hexBr
                            (fun p' it' hp' hex' e₁' e₂' h' =>
                              evalSymStmtsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                                br.state blk.statements ac p' hp' hex' h')
                            hbrAgree
                    · exact evalSymEnumArmsITree?_congr ctx sglob dropOracle callOracle hdrop hcall
                        Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post hcomp.2 hexR
                        (fun b hb => hFields b (.tail _ hb)) p htl fieldVals e₁ e₂ hagree
              · rename_i hnone; cases (hblk.symm.trans hnone)
            · cases hcomp
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))
end

private theorem tebSynthesizeSlotClosure_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult) (contract : FinalSymContract)
    {e₁ e₂ : SymExecEnv ctx} (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs)
    (ρ : RegionVar) (isPipe : Bool) (inSlots outSlots : List SymTy) :
    synthesizeSlotClosure ctx initRes contract e₁ ρ isPipe inSlots outSlots =
      synthesizeSlotClosure ctx initRes contract e₂ ρ isPipe inSlots outSlots := by
  funext a_in
  simp only [synthesizeSlotClosure, hs, hb]

private theorem tebSynthesizeFinalBackTupleAux_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult) (contract : FinalSymContract)
    {e₁ e₂ : SymExecEnv ctx} (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs) :
    ∀ (regs : List RegionVar),
      synthesizeFinalBackTupleAux ctx initRes contract e₁ regs =
        synthesizeFinalBackTupleAux ctx initRes contract e₂ regs
  | [] => rfl
  | [ρ] => by
    rw [synthesizeFinalBackTupleAux.eq_def]; rw [synthesizeFinalBackTupleAux.eq_def]
    by_cases hni : contract.info.sig.nestedInnerRegions.contains ρ
    · simp only [hni, ↓reduceDIte]
      congr 1
      exact Prod.ext (tebSynthesizeSlotClosure_congr ctx initRes contract hs hb ρ true _ _)
        (tebSynthesizeSlotClosure_congr ctx initRes contract hs hb ρ false _ _)
    · simp only [hni, Bool.false_eq_true, ↓reduceDIte]
      rw [tebSynthesizeSlotClosure_congr ctx initRes contract hs hb]
  | ρ₁ :: ρ₂ :: rest => by
    rw [synthesizeFinalBackTupleAux.eq_def]; rw [synthesizeFinalBackTupleAux.eq_def]
    exact Prod.ext
      (tebSynthesizeFinalBackTupleAux_congr ctx initRes contract hs hb [ρ₁])
      (tebSynthesizeFinalBackTupleAux_congr ctx initRes contract hs hb (ρ₂ :: rest))
termination_by regs => regs.length

theorem evalFinalRetAndBacks_congr {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult)
    {Ω_end Ω_fin : SymState} {contract : FinalSymContract}
    (hfin : FinalSymDag krate initRes Ω_end opaqueAdts Ω_fin contract)
    (hinf : inferSigSlots? krate ctx.aliasFuel fd = some contract.info)
    (fuel : Nat) {e₁ e₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω_end e₁ e₂) :
    let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω_end env.vals fuel contract.retVal contract.info.sig.output
    evalFinalRetAndBacks krate fd ctx initRes contract hinf valOf e₁ =
      evalFinalRetAndBacks krate fd ctx initRes contract hinf valOf e₂ := by
  intro valOf
  have hret0 : Ω_end.getLocal? 0 = some (.live contract.retVal) := by
    cases hfin with
    | mk _ _ _ hret_loc _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => subst hc; exact hret_loc
  have hev : valOf e₁ = valOf e₂ :=
    evalSymValFn?_congr ctx Ω_end hagree.2.2 fuel contract.retVal contract.info.sig.output
      fun s t ht => hagree.2.2 s t (by
        simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl (.inl ⟨(0, .live contract.retVal), (Ω_end.getLocal?_eq_some_iff_mem_toList 0 _).mp hret0, ht⟩))
  have hback : synthesizeFinalBackTuple ctx initRes contract e₁ =
      synthesizeFinalBackTuple ctx initRes contract e₂ :=
    tebSynthesizeFinalBackTupleAux_congr ctx initRes contract hagree.1 hagree.2.1 _
  dsimp only [evalFinalRetAndBacks]
  rw [hev, hback]

theorem tebDropGlueInit_agrees {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω₀ : SymState} {v_init : SymVal} {ty : SymTy} {a_self : ctx.carrier ty}
    (hsglob : StaticGlobalSigValid Ω₀ sglob)
    (hdisjB : tebStateStaticDisjLoanShrB Ω₀ = true)
    (hsymsIn : tebStateTypedSymsIn Ω₀ v_init = true)
    {env₀ : SymExecEnv ctx} (hslots : env₀.slots = SlotValMap.empty ctx)
    (hbacks : env₀.backs = (fun _ m => pure m))
    (heval : EvalSymVal krate opaqueAdts ctx sglob Ω₀ env₀.vals v_init ty a_self) :
    EnvStateAgree Ω₀ env₀
      { vals := buildSymValEnvFromVal krate opaqueAdts ctx Ω₀ 1 v_init ty a_self (SymValEnv.empty ctx)
        slots := SlotValMap.empty ctx
        backs := fun _ m => pure m } := by
  refine ⟨hslots, hbacks, fun σ τ₀ hst => ?_⟩
  have hreach := tebStateTypedSymsIn_sound hsymsIn hst
  exact (buildSymValEnvFromVal_eq_of_eval ctx hsglob (tebStateStaticDisjLoanShrB_sound hdisjB)
    (1, sizeOf v_init, sizeOf ty) 1 v_init ty a_self (SymValEnv.empty ctx) rfl heval σ τ₀).1 hreach |>.symm

end BodyEvalCongruence

end Aeneas.Elab