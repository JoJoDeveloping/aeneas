/-
  Wave-3C `M60`: Control-Flow, Switch, `.tau`-Loop, & `SymEval` Induction Soundness
  (`Proofs.Aeneas.IrisWP.StmtSoundControl`, companion to `StmtSoundControlCore`).

  Proves `symEval_sound`, `symEvalStmts_sound`, and `symEvalStmts_sound_4conj` by structural
  induction over canonical `SymEval` derivations (`SymEvalCanonical`, with `SymEvalCanonical.toSymEval`
  projecting directly to `Aeneas.Sym.SymEval`), importing `StmtSoundControlCore` for
  `CharonSimInvCtrl`, `ControlLeafHyps`, `LAstWPHdr`, and structured loop/control rules.
-/
import Proofs.Aeneas.IrisWP.StmtSoundControlCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Canonical `SymEval` Derivation & 0-Step / Return Structural Helpers -/

section CanonicalSymEval

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Target discriminator ensuring `reorgPre`, `stateRelPre`, and `postWeaken` only wrap `.stmt` or `.stmts`
    (never discarding `xf` on ignored `.intArms`/`.enumArms` list builders). -/
def isStmtOrStmtsTarget {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} : SymEvalTarget ctx → Bool
  | .stmt _ | .stmts _ => true
  | .intArms .. | .enumArms .. => false

/-- Canonical `SymEval` derivation in which `.intArms` and `.enumArms` are constructed purely from
    `intArmsNil`/`intArmsCons` and `enumArmsNil`/`enumArmsCons` while `reorgPre`, `stateRelPre`,
    and `postWeaken` wrap `.stmt` or `.stmts` (`htgt : isStmtOrStmtsTarget tgt = true`). -/
inductive SymEvalCanonical (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    (argCount : Nat) :
    SymState → SymEvalTarget ctx → SymPost →
    (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))) → Prop where
  | basicLeaf {Ω : SymState} {s : MiniRust.LLBC.Statement} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hbasic : isBasicCharonStmt argCount s)
      (hsym : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) post it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω (.stmt s) post it_s
  | storageLiveParam {Ω : SymState} {loc : LocalId} {v : SymVal} {post : SymPost}
      (hle : loc ≤ argCount)
      (hlive : Ω.getLocal? loc = some (.live v))
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageLive loc)) post (fun env => pure (.normal env))
  | storageDeadParam {Ω : SymState} {loc : LocalId} {post : SymPost}
      (hle : loc ≤ argCount)
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.StorageDead loc)) post (fun env => pure (.normal env))
  | dropLeaf {Ω : SymState} {pl : MiniRust.LLBC.Place} {fnPtr : MiniRust.LLBC.FnPtr}
      {kind : DropKind} {uw : MiniRust.LLBC.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hsym : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Drop pl fnPtr kind uw)) post it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Drop pl fnPtr kind uw)) post it_s
  | callLeaf {Ω : SymState} {c : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place}
      {uw : MiniRust.LLBC.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hsym : SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Call c dest uw)) post it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt (.Call c dest uw)) post it_s
  | «assert» {Ω Ω₁ : SymState} {data : AssertData} {uw : MiniRust.LLBC.Block}
      {v_c : SymVal} {it_c : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {post : SymPost}
      (hcond : EvalOperand krate opaqueAdts ctx sglob Ω data.cond v_c (.scalar .Bool) Ω₁ it_c)
      (hpost : post.get .cont_normal = some Ω₁) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Assert data uw)) post
        (fun env => do
          let (env₁, a_b) ← it_c env
          let b : Bool := cast ctx.carrier_bool a_b
          if b == data.expected then pure (.normal env₁)
          else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
          else Aeneas.ITree.panic)
  | panicStmt {Ω : SymState} {c : MiniRust.LLBC.Call} {uw : MiniRust.LLBC.Block} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Panic c uw)) post (fun _ => Aeneas.ITree.panic)
  | switchConcreteBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
      {v_s : SymVal} {b : Bool} {blk : MiniRust.LLBC.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_br : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s)
      (hbool : v_s = .bool b)
      (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => (n != 0) == b | none => false)]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω₁ (.stmts blk.statements) post it_br) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do let (env₁, _) ← it_s env; it_br env₁)
  | switchSymBool {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
      {σ : SymId} {blkT blkF : MiniRust.LLBC.Block} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar .Bool))}
      {it_T it_F : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee (.sym σ (.scalar .Bool)) (.scalar .Bool) Ω₁ it_s)
      (hgetT : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n != 0 | none => false)]? = some blkT)
      (hgetF : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == 0 | none => false)]? = some blkF)
      (hbrT : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkT.statements) post it_T)
      (hbrF : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blkF.statements) post it_F) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let (env₁, a_b) ← it_s env
          let b : Bool := cast ctx.carrier_bool a_b
          if b then it_T env₁ else it_F env₁)
  | intArmsNil {Ω₁ : SymState} {allBranches : List MiniRust.LLBC.Block} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms [] allBranches []) post (fun env => pure (.normal env))
  | intArmsCons {Ω₁ : SymState} {c : ConstExpr} {brIdx : Nat} {rest : List (ConstExpr × Nat)}
      {allBranches : List MiniRust.LLBC.Block} {k : Int} {blk : MiniRust.LLBC.Block} {post : SymPost}
      {it_k it_rest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hk : constExprMatchInt? c = some k)
      (hblk : allBranches[brIdx]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_k)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms rest allBranches restArms) post it_rest) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms ((c, brIdx) :: rest) allBranches ((k, it_k) :: restArms)) post (fun env => pure (.normal env))
  | switchInt {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
      {v_s : SymVal} {ity : IntegerTy} {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      {it_arms : List (Int × (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign it_def : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {blk_d : MiniRust.LLBC.Block}
      (hscrut : EvalOperand krate opaqueAdts ctx sglob Ω data.scrutinee v_s (.scalar (.Integer ity)) Ω₁ it_s)
      (harms : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.intArms data.branches branches it_arms) post it_arms_ign)
      (hget_d : branches[data.fallback]? = some blk_d)
      (hdef : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk_d.statements) post it_def) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let (env₁, a_i) ← it_s env
          match carrierToScalarVal? ctx (.Integer ity) a_i with
          | some sv =>
            match sv.intVal? with
            | some n =>
              match it_arms.find? (fun p => p.1 == n) with
              | some (_, it_k) => it_k env₁
              | none => it_def env₁
            | none => Aeneas.ITree.ub "non-integer scalar in switchInt"
          | none => Aeneas.ITree.ub "invalid scalar carrier in switchInt")
  | switchEnumConcrete {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
      {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal}
      {adtTy : SymTy} {blk : MiniRust.LLBC.Block} {post : SymPost}
      {it_br : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hcopy : data.scrutinee = .Copy pl)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t (.variant tyId vid disc fs) adtTy)
      (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == disc | none => false)]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁ (.stmts blk.statements) post it_br) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do let env₁ ← it_pl env; it_br env₁)
  | enumArmsNil {Ω : SymState} (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List MiniRust.LLBC.Block) {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms [] dataBranches fallback allBranches []) post (fun env => pure (.normal env))
  | enumArmsCons {Ω : SymState} {br : ExpandEnumBranch} {rest : List ExpandEnumBranch}
      {dataBranches : List (ConstExpr × Nat)} {fallback : Nat} {allBranches : List MiniRust.LLBC.Block}
      {blk : MiniRust.LLBC.Block} {post : SymPost}
      {it_br it_rest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {restArms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      (hblk : allBranches[switchTargetIdx dataBranches fallback (fun c =>
        match constExprMatchInt? c with | some n => n == br.disc | none => false)]? = some blk)
      (hbr : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        br.state (.stmts blk.statements) post it_br)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms rest dataBranches fallback allBranches restArms) post it_rest) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.enumArms (br :: rest) dataBranches fallback allBranches
          ((br.disc, fun fieldVals env =>
            match bindSymPairsTyped? ctx br.fields fieldVals env.vals with
            | some Γ_br => it_br (env.withVals (fun _ => Γ_br))
            | none => Aeneas.ITree.ub "enum field mismatch") :: restArms)) post
        (fun env => pure (.normal env))
  | switchEnumSym {Ω Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
      {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_scrut : SymHole} {tyId : TypeDeclId}
      {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {enumBranches : List ExpandEnumBranch}
      {it_arms : List (Int × (List (Σ τ : SymTy, ctx.carrier τ) →
        SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
      {it_arms_ign : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      {post : SymPost}
      (hcopy : data.scrutinee = .Copy pl)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h_scrut)
      (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
        h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
      (hexp : ExpandSymEnum krate opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
      (harms : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
        (.enumArms enumBranches data.branches data.fallback branches it_arms) post it_arms_ign) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Switch data branches)) post
        (fun env => do
          let env₁ ← it_pl env
          match env₁.vals σ (.adt tyId rs ts cs trs) with
          | none => Aeneas.ITree.ub "missing sym enum"
          | some a_enum =>
            match ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum with
            | none => Aeneas.ITree.ub "invalid enum variant"
            | some (_vid, d, ⟨fieldTys, tup⟩) =>
              let env₁' := match h_scrut.read? Ω₁ with
                | some (.symB _ _) =>
                  match enumBranches.find? (fun br => br.disc == d) with
                  | some br =>
                    prePackAdtBacks ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁
                  | none => env₁
                | _ => env₁
              match it_arms.find? (fun p => p.1 == d) with
              | some (_, it_br_fn) => it_br_fn (unpackRightProd ctx fieldTys tup) env₁'
              | none => Aeneas.ITree.ub "missing sym enum arm")
  | loop {Ω Ω_inv : SymState} {body : MiniRust.LLBC.Block} {post : SymPost}
      {xf_init : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it_body : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hinit : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω_inv xf_init)
      (hbody : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Loop body)) post
        (fun env => do
          let env_inv ← xf_init env
          Aeneas.ITree.loop (fun env_cur => do
            match ← it_body env_cur with
            | .normal env' => pure (.inl env')
            | .contLoop 0 env' => pure (.inl env')
            | .brk 0 env' => pure (.inr (.normal env'))
            | .brk (d + 1) env' => pure (.inr (.brk d env'))
            | .contLoop (d + 1) env' => pure (.inr (.contLoop d env'))
            | .ret env' => pure (.inr (.ret env'))) env_inv)
  | «break» {Ω : SymState} (d : Nat) {post : SymPost}
      (hpost : post.get (.brk d) = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Break d)) post (fun env => pure (.brk d env))
  | «continue» {Ω : SymState} (d : Nat) {post : SymPost}
      (hpost : post.get (.cont_loop d) = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Continue d)) post (fun env => pure (.contLoop d env))
  | «return» {Ω : SymState} {v_ret : SymVal} {post : SymPost}
      (hlive : Ω.getLocal? 0 = some (.live v_ret))
      (howned : v_ret.isOwnedReturned = true)
      (hpost : post.get .ret = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .Return) post (fun env => pure (.ret env))
  | unwindTerminate {Ω : SymState} (fid : FunDeclId) {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.UnwindTerminate fid)) post (fun _ => Aeneas.ITree.panic)
  | unwindResume {Ω : SymState} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .UnwindResume) post (fun _ => Aeneas.ITree.panic)
  | undefinedBehavior {Ω : SymState} {post : SymPost} :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .UndefinedBehavior) post (fun _ => Aeneas.ITree.ub "LLBC UndefinedBehavior")
  | nop {Ω : SymState} {post : SymPost}
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt .Nop) post (fun env => pure (.normal env))
  | unsupported {Ω : SymState} (tag : String) {post : SymPost}
      (hpost : post.normal? = none) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω
        (.stmt (.Unsupported tag)) post (fun _ => Aeneas.ITree.ub ("LLBC Unsupported: " ++ tag))
  | nil {Ω : SymState} {post : SymPost}
      (hpost : post.get .cont_normal = some Ω) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts []) post (fun env => pure (.normal env))
  | cons {Ω Ω_mid : SymState} {s : MiniRust.LLBC.Statement} {ss : List MiniRust.LLBC.Statement}
      {post : SymPost}
      {it_s it_ss : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hs : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt s) (post.withNormal Ω_mid) it_s)
      (hss : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω_mid (.stmts ss) post it_ss) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (s :: ss)) post
        (fun env => do
          match ← it_s env with
          | .normal env' => it_ss env'
          | .brk d env' => pure (.brk d env')
          | .contLoop d env' => pure (.contLoop d env')
          | .ret env' => pure (.ret env'))
  | consDiverge {Ω : SymState} {s : MiniRust.LLBC.Statement} {ss : List MiniRust.LLBC.Statement}
      {post : SymPost}
      {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hs : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmt s) { post with normal? := none } it_s) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (s :: ss)) post it_s
  | shallowBoxDrop {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
      {tmpPl bPl destPl : MiniRust.LLBC.Place} {c : MiniRust.LLBC.Call} {uw : MiniRust.LLBC.Block}
      {rest : List MiniRust.LLBC.Statement} {post : SymPost}
      {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
      {it_b it_tmp it_dest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal}
      {it_rest : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (hdropCall : isShallowBoxDropCall krate c.func = true)
      (hargs : c.args = [.Move tmpPl])
      (hb_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω bPl sp_b Ω_b it_b)
      (hb_bounds : PlaceBoundsOk Ω_b sp_b) (hb_res : ResolvePlace Ω_b sp_b h_b)
      (hb_box : noAliasedBoxDerefPtr Ω_b sp_b = true) (hb_notInShr : h_b.insideLoanShr = false)
      (hb_ty : placeSymTy? krate ctx.aliasFuel bPl = some (.box innerTy))
      (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy)))
      (htmp_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
      (htmp_bounds : PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc))
      (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
      (htmp_box : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true)
      (htmp_notInShr : h_tmp.insideLoanShr = false)
      (htmp_ty : ∃ ρ, placeSymTy? krate ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut))
      (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old)
      (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
      (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁)
      (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
      (hdest_expr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω₂ destPl sp_dest Ω_destPre it_dest)
      (hdest_bounds : PlaceBoundsOk Ω_destPre sp_dest)
      (hdest_res : ResolvePlace Ω_destPre sp_dest h_dest)
      (hdest_box : noAliasedBoxDerefPtr Ω_destPre sp_dest = true)
      (hdest_notInShr : h_dest.insideLoanShr = false)
      (hdest_ty : placeSymTy? krate ctx.aliasFuel destPl = some .unit)
      (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
      (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
      (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω₃ (.stmts rest) post it_rest) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω (.stmts (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest)) post
        (fun env => do
          let env₁ ← it_b env
          let env₂ ← it_tmp env₁
          let env₃ ← it_dest env₂
          it_rest env₃)
  | reorgPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (htgt : isStmtOrStmtsTarget tgt = true)
      (hreorg : ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω' tgt post it) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post (fun env => xf env >>= it)
  | stateRelPre {Ω Ω' : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
      {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (htgt : isStmtOrStmtsTarget tgt = true)
      (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf)
      (hrest : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω' tgt post it) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post (fun env => xf env >>= it)
  | postWeaken {Ω : SymState} {tgt : SymEvalTarget ctx} {post₁ post₂ : SymPost}
      {xf : SymOutcome → SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
      (htgt : isStmtOrStmtsTarget tgt = true)
      (hbody : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post₁ it)
      (hweak : SymPostRefines krate opaqueAdts ctx sglob post₁ post₂ xf) :
      SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount
        Ω tgt post₂
        (fun env => do
          match ← it env with
          | .normal env' => do let env'' ← xf .cont_normal env'; pure (.normal env'')
          | .brk d env' => do let env'' ← xf (.brk d) env'; pure (.brk d env'')
          | .contLoop d env' => do let env'' ← xf (.cont_loop d) env'; pure (.contLoop d env'')
          | .ret env' => do let env'' ← xf .ret env'; pure (.ret env''))

/-- Every `SymEvalCanonical` derivation projects directly to `Aeneas.Sym.SymEval`. -/
theorem SymEvalCanonical.toSymEval {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (h : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it) :
    SymEval krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it := by
  induction h with
  | basicLeaf _ hsym => exact hsym
  | storageLiveParam hle hlive hpost => exact .storageLiveParam hle hlive hpost
  | storageDeadParam hle hpost => exact .storageDeadParam hle hpost
  | dropLeaf hsym => exact hsym
  | callLeaf hsym => exact hsym
  | «assert» hcond hpost => exact .assert hcond hpost
  | panicStmt => exact .panicStmt
  | switchConcreteBool hscrut hbool hget _ ih => exact .switchConcreteBool hscrut hbool hget ih
  | switchSymBool hscrut hgetT hgetF _hbrT _hbrF ihT ihF => exact .switchSymBool hscrut hgetT hgetF ihT ihF
  | intArmsNil => exact .intArmsNil
  | intArmsCons hk hblk _ _ ih_br ih_rest => exact .intArmsCons hk hblk ih_br ih_rest
  | switchInt hscrut _ hget_d _ ih_arms ih_def => exact .switchInt hscrut ih_arms hget_d ih_def
  | switchEnumConcrete hcopy hexpr hbounds hres hread hget _ ih =>
    exact .switchEnumConcrete hcopy hexpr hbounds hres hread hget ih
  | enumArmsNil dB fb aB => exact .enumArmsNil dB fb aB
  | enumArmsCons hblk _ _ ih_br ih_rest => exact .enumArmsCons hblk ih_br ih_rest
  | switchEnumSym hcopy hexpr hbounds hres hread hexp _harms ih_arms =>
    exact .switchEnumSym hcopy hexpr hbounds hres hread hexp ih_arms
  | loop hinit _ ih_body => exact .loop hinit ih_body
  | «break» d hpost => exact .break d hpost
  | «continue» d hpost => exact .continue d hpost
  | «return» hlive howned hpost => exact .return hlive howned hpost
  | unwindTerminate fid => exact .unwindTerminate fid
  | unwindResume => exact .unwindResume
  | undefinedBehavior => exact .undefinedBehavior
  | nop hpost => exact .nop hpost
  | unsupported tag hpost => exact .unsupported tag hpost
  | nil hpost => exact .nil hpost
  | cons _ _ ih_s ih_ss => exact .cons ih_s ih_ss
  | consDiverge _ ih_s => exact .consDiverge ih_s
  | shallowBoxDrop a b c d e f g h0 i j k l m n o p q r s t u v w x y z aa ab _hrest ih_rest =>
    exact .shallowBoxDrop a b c d e f g h0 i j k l m n o p q r s t u v w x y z aa ab ih_rest
  | reorgPre _ hreorg _ ih => exact .reorgPre hreorg ih
  | stateRelPre _ hrel _ ih => exact .stateRelPre hrel ih
  | postWeaken _ _ hweak ih => exact .postWeaken ih hweak

private theorem basicStmt_not_zeroOrRet {argCount : Nat} {s : MiniRust.LLBC.Statement}
    (h : isBasicCharonStmt argCount s) :
    (isZeroStepStmt argCount s || isReturnCharonStmt s) = false := by
  cases s <;>
    simp only [isBasicCharonStmt, isZeroStepStmt, isReturnCharonStmt, Bool.or_false,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h ⊢
  all_goals first
    | rfl
    | exact False.elim h
    | exact ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h), Nat.not_le_of_gt h⟩

private theorem zeroStep_normal_ne_none_aux
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hd : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it_s) :
    ∀ {s : MiniRust.LLBC.Statement},
      tgt = .stmt s → isZeroStepStmt argCount s = true → post.normal? = none → False := by
  induction hd with
  | basicLeaf hbasic _ =>
    intro s hteq hzero _
    injection hteq with hseq; subst hseq
    have hf := basicStmt_not_zeroOrRet hbasic
    simp [hzero] at hf
  | nop hpost | storageLiveParam _ _ hpost | storageDeadParam _ hpost =>
    intro _ _ _ hn; simp [SymPost.get, hn] at hpost
  | reorgPre _ _ _ ih | stateRelPre _ _ _ ih =>
    intro _ hteq hzero hn; exact ih hteq hzero hn
  | postWeaken _ _ hweak ih =>
    rename_i _ _ post₁ post₂ _ _ _ _
    intro _ hteq hzero hn
    refine ih hteq hzero ?_
    cases hp1 : post₁.normal? with
    | none => rfl
    | some Ω₁ =>
      obtain ⟨Ω₂, hp2, _⟩ := hweak .cont_normal Ω₁ (by simpa [SymPost.get] using hp1)
      simp [SymPost.get, hn] at hp2
  | _ =>
    intro s hteq hzero _
    cases hteq <;> simp [isZeroStepStmt] at hzero

private theorem zeroStep_stmt_lupd_aux
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    {Ω : SymState} {tgt : SymEvalTarget sc.ctx} {post : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hd : SymEvalCanonical krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle
      ctx.sb.argCount Ω tgt post it_s) :
    ∀ {s : MiniRust.LLBC.Statement} (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      tgt = .stmt s → isZeroStepStmt ctx.sb.argCount s = true →
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ Ω₁ env₁,
          ⌜post.get .cont_normal = some Ω₁⌝ ∗
          CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ ∗
          Φ_s (.normal env₁)) := by
  induction hd with
  | basicLeaf hbasic _ =>
    intro s _ _ _ hteq hzero
    injection hteq with hseq; subst hseq
    have hf := basicStmt_not_zeroOrRet hbasic
    simp [hzero] at hf
  | nop hpost | storageLiveParam _ _ hpost | storageDeadParam _ hpost =>
    intro _ fr env_exec Φ_s _ _
    unfold LUpd1 LUpd
    iintro Hsim Hwp Hframe Hpool
    ihave Hwp' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env_exec) Φ_s $$ Hwp
    imod Hwp'
    imodintro
    iframe Hframe Hpool
    iexists _, env_exec
    isplitr; · ipureintro; exact hpost
    iframe Hsim Hwp'
  | reorgPre _ hreorg _ ih =>
    intro _ fr env_exec Φ_s hteq hzero
    iintro Hsim Hwp
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := hyps.reorg_sound fr env_exec _ hreorg $$ Hsim Hwp_b
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd
    iintro ⟨%env₁, Hwp1, Hsim1⟩
    iapply (ih fr env₁ Φ_s hteq hzero) $$ Hsim1 Hwp1
  | stateRelPre _ hrel _ ih =>
    intro _ fr env_exec Φ_s hteq hzero
    iintro Hsim Hwp
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := hyps.stateRel_sound fr env_exec _ hrel $$ Hsim Hwp_b
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd
    iintro ⟨%env₁, Hwp1, Hsim1⟩
    iapply (ih fr env₁ Φ_s hteq hzero) $$ Hsim1 Hwp1
  | postWeaken _ _ hweak ih =>
    rename_i Ω₀ tgt_w post₁ post₂ xf it_w _ _
    intro _ fr env_exec Φ_s hteq hzero
    iintro Hsim Hwp
    ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_w env_exec)
      (symWeakenCont xf) Φ_s $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
    ihave Hupd1 := ih fr env_exec
      (fun ex => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (symWeakenCont xf ex) Φ_s)
      hteq hzero $$ Hsim Hwp_b
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd1
    iintro ⟨%Ω₁, %env₁, %hp1, Hsim1, Hwp1⟩
    obtain ⟨Ω₂, hp2, hrel⟩ := hweak .cont_normal Ω₁ hp1
    dsimp only [symWeakenCont]
    ihave Hwp1_b := wpWith_bind_inv (xf .cont_normal env₁) (fun e'' => pure (.normal e'')) Φ_s $$ Hwp1
    ihave Hupd2 := hyps.stateRel_sound fr env₁ _ hrel $$ Hsim1 Hwp1_b
    unfold LUpd1 LUpd
    iintro Hframe Hpool
    imod Hupd2 $$ Hframe Hpool with ⟨Hframe', Hpool', %env₂, Hpure, Hsim2⟩
    ihave Hpure' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env₂) Φ_s $$ Hpure
    imod Hpure'
    imodintro
    iframe Hframe' Hpool'
    iexists Ω₂, env₂
    isplitr; · ipureintro; exact hp2
    iframe Hsim2 Hpure'
  | _ =>
    intro s _ _ _ hteq hzero
    cases hteq <;> simp [isZeroStepStmt] at hzero

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem wpWith_zeroStep_only_normal_aux
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hd : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it_s) :
    ∀ {s : MiniRust.LLBC.Statement} (env : SymExecEnv ctx)
      (Φ Ψ : SymExitVal (SymExecEnv ctx) → IProp GF),
      tgt = .stmt s → isZeroStepStmt argCount s = true →
      (∀ e, Φ (.normal e) ⊢@{IProp GF} Ψ (.normal e)) →
      wpWith MSpecs ⊤ TermPost (it_s env) Φ ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (it_s env) Ψ := by
  induction hd with
  | basicLeaf hbasic _ =>
    intro s _ _ _ hteq hzero _
    injection hteq with hseq; subst hseq
    have hf := basicStmt_not_zeroOrRet hbasic
    simp [hzero] at hf
  | nop _ | storageLiveParam _ _ _ | storageDeadParam _ _ =>
    intro _ env Φ Ψ _ _ h
    rw [wpWith_pure, wpWith_pure]
    iintro >H; imodintro; iapply (h env) $$ H
  | reorgPre _ _ _ ih | stateRelPre _ _ _ ih =>
    intro _ env Φ Ψ hteq hzero h
    rw [wpWith_bind_eq, wpWith_bind_eq]
    exact wpWith_mono fun env' => ih env' Φ Ψ hteq hzero h
  | postWeaken _ _ _ ih =>
    rename_i xf it_w _ _ _
    intro _ env Φ Ψ hteq hzero h
    have hbind_eq :
        (do
          match ← it_w env with
          | .normal env' => do let env'' ← xf .cont_normal env'; pure (.normal env'')
          | .brk d env' => do let env'' ← xf (.brk d) env'; pure (.brk d env'')
          | .contLoop d env' => do let env'' ← xf (.cont_loop d) env'; pure (.contLoop d env'')
          | .ret env' => do let env'' ← xf .ret env'; pure (.ret env'')) =
        (it_w env >>= symWeakenCont xf) := by
      congr 1; funext ex; cases ex <;> rfl
    dsimp only
    rw [hbind_eq, wpWith_bind_eq, wpWith_bind_eq]
    refine ih env _ _ hteq hzero fun e' => ?_
    dsimp only [symWeakenCont]
    rw [wpWith_bind_eq, wpWith_bind_eq]
    refine wpWith_mono fun e'' => ?_
    rw [wpWith_pure, wpWith_pure]
    iintro >H; imodintro; iapply (h e'') $$ H
  | _ =>
    intro s _ _ _ hteq hzero _
    cases hteq <;> simp [isZeroStepStmt] at hzero

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem wpWith_return_only_ret_aux
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it_s : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hd : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it_s) :
    ∀ (env : SymExecEnv ctx) (Φ Ψ : SymExitVal (SymExecEnv ctx) → IProp GF),
      tgt = .stmt .Return →
      (∀ e, Φ (.ret e) ⊢@{IProp GF} Ψ (.ret e)) →
      wpWith MSpecs ⊤ TermPost (it_s env) Φ ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (it_s env) Ψ := by
  induction hd with
  | basicLeaf hbasic _ =>
    intro _ _ _ hteq _
    injection hteq with hseq; subst hseq
    cases hbasic
  | «return» _ _ _ =>
    intro env Φ Ψ _ h
    rw [wpWith_pure, wpWith_pure]
    iintro >H; imodintro; iapply (h env) $$ H
  | reorgPre _ _ _ ih | stateRelPre _ _ _ ih =>
    intro env Φ Ψ hteq h
    rw [wpWith_bind_eq, wpWith_bind_eq]
    exact wpWith_mono fun env' => ih env' Φ Ψ hteq h
  | postWeaken _ _ _ ih =>
    rename_i xf it_w _ _ _
    intro env Φ Ψ hteq h
    have hbind_eq :
        (do
          match ← it_w env with
          | .normal env' => do let env'' ← xf .cont_normal env'; pure (.normal env'')
          | .brk d env' => do let env'' ← xf (.brk d) env'; pure (.brk d env'')
          | .contLoop d env' => do let env'' ← xf (.cont_loop d) env'; pure (.contLoop d env'')
          | .ret env' => do let env'' ← xf .ret env'; pure (.ret env'')) =
        (it_w env >>= symWeakenCont xf) := by
      congr 1; funext ex; cases ex <;> rfl
    dsimp only
    rw [hbind_eq, wpWith_bind_eq, wpWith_bind_eq]
    refine ih env _ _ hteq fun e' => ?_
    dsimp only [symWeakenCont]
    rw [wpWith_bind_eq, wpWith_bind_eq]
    refine wpWith_mono fun e'' => ?_
    rw [wpWith_pure, wpWith_pure]
    iintro >H; imodintro; iapply (h e'') $$ H
  | _ =>
    intro _ _ _ hteq _
    cases hteq

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem wpWith_noStepReturn_only_ret_aux
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {Ω : SymState} {tgt : SymEvalTarget ctx} {post : SymPost}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hd : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω tgt post it) :
    ∀ {ss : List MiniRust.LLBC.Statement} (env : SymExecEnv ctx)
      (Φ Ψ : SymExitVal (SymExecEnv ctx) → IProp GF),
      tgt = .stmts ss → stmtsNoStepReturn argCount ss = true →
      (∀ e, Φ (.ret e) ⊢@{IProp GF} Ψ (.ret e)) →
      wpWith MSpecs ⊤ TermPost (it env) Φ ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost (it env) Ψ := by
  induction hd with
  | nil _ =>
    intro ss _ _ _ hteq hnsr _
    injection hteq with hseq; subst hseq
    cases hnsr
  | shallowBoxDrop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ss _ _ _ hteq hnsr _
    injection hteq with hseq; subst hseq
    cases hnsr
  | reorgPre _ _ _ ih | stateRelPre _ _ _ ih =>
    intro _ env Φ Ψ hteq hnsr h
    rw [wpWith_bind_eq, wpWith_bind_eq]
    exact wpWith_mono fun env' => ih env' Φ Ψ hteq hnsr h
  | postWeaken _ _ _ ih =>
    rename_i xf it_w _ _ _
    intro _ env Φ Ψ hteq hnsr h
    have hbind_eq :
        (do
          match ← it_w env with
          | .normal env' => do let env'' ← xf .cont_normal env'; pure (.normal env'')
          | .brk d env' => do let env'' ← xf (.brk d) env'; pure (.brk d env'')
          | .contLoop d env' => do let env'' ← xf (.cont_loop d) env'; pure (.contLoop d env'')
          | .ret env' => do let env'' ← xf .ret env'; pure (.ret env'')) =
        (it_w env >>= symWeakenCont xf) := by
      congr 1; funext ex; cases ex <;> rfl
    dsimp only
    rw [hbind_eq, wpWith_bind_eq, wpWith_bind_eq]
    refine ih env _ _ hteq hnsr fun e' => ?_
    dsimp only [symWeakenCont]
    rw [wpWith_bind_eq, wpWith_bind_eq]
    refine wpWith_mono fun e'' => ?_
    rw [wpWith_pure, wpWith_pure]
    iintro >H; imodintro; iapply (h e'') $$ H
  | cons hs _hss _ih_s ih_ss =>
    rename_i _ _ s ss₀ _ it_s it_ss
    intro ss env Φ Ψ hteq hnsr h
    injection hteq with hseq; subst hseq
    have hbind_eq :
        (do
          match ← it_s env with
          | .normal env' => it_ss env'
          | .brk d env' => pure (.brk d env')
          | .contLoop d env' => pure (.contLoop d env')
          | .ret env' => pure (.ret env')) =
        (it_s env >>= symConsCont it_ss) := by
      congr 1; funext ex; cases ex <;> rfl
    dsimp only
    rw [hbind_eq, wpWith_bind_eq, wpWith_bind_eq]
    cases hret : isReturnCharonStmt s with
    | true =>
      have hsr : s = .Return := by cases s <;> first | rfl | cases hret
      subst hsr
      refine wpWith_return_only_ret_aux MSpecs TermPost hs env _ _ rfl fun e' => ?_
      dsimp only [symConsCont]
      rw [wpWith_pure, wpWith_pure]
      iintro >H; imodintro; iapply (h e') $$ H
    | false =>
      simp only [stmtsNoStepReturn, hret, Bool.false_or, Bool.and_eq_true] at hnsr
      refine wpWith_zeroStep_only_normal_aux MSpecs TermPost hs env _ _ rfl hnsr.1 fun e' => ?_
      dsimp only [symConsCont]
      exact ih_ss e' Φ Ψ rfl hnsr.2 h
  | consDiverge hs _ih_s =>
    rename_i _ s ss₀ post_d _
    intro ss env Φ Ψ hteq hnsr h
    injection hteq with hseq; subst hseq
    cases hret : isReturnCharonStmt s with
    | true =>
      have hsr : s = .Return := by cases s <;> first | rfl | cases hret
      subst hsr
      exact wpWith_return_only_ret_aux MSpecs TermPost hs env Φ Ψ rfl h
    | false =>
      simp only [stmtsNoStepReturn, hret, Bool.false_or, Bool.and_eq_true] at hnsr
      exact False.elim (zeroStep_normal_ne_none_aux hs rfl hnsr.1 rfl)
  | _ =>
    intro _ _ _ _ hteq _ _
    cases hteq

end CanonicalSymEval

/-! ## Section 2: Main `SymEval` Inductive Soundness Theorem (`M60`) -/

section SymEvalMainSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem find_intArm_mem {α : Type _} :
    ∀ {arms : List (Int × α)} {n : Int} {v : α},
      arms.find? (fun p => p.1 == n) = some (n, v) →
      (n, v) ∈ arms
  | (k, w) :: rest, n, v, h => by
    simp only [List.find?] at h
    by_cases hk : (k == n) = true
    · simp only [hk, Option.some.injEq] at h
      have hk_eq : k = n := beq_iff_eq.mp hk
      cases h; rw [← hk_eq]; exact .head _
    · simp only [hk] at h
      exact .tail _ (find_intArm_mem h)

private theorem find_fst_eq {α : Type _} :
    ∀ {arms : List (Int × α)} {n k : Int} {v : α},
      arms.find? (fun p => p.1 == n) = some (k, v) →
      k = n
  | (k₀, _) :: rest, n, k, v, h => by
    simp only [List.find?] at h
    by_cases hk : (k₀ == n) = true
    · simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ beq_iff_eq.mp hk
    · simp only [hk] at h
      exact find_fst_eq h

private theorem intArms_find_none_of_not_mem
    {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {dropOracle : DropSpecOracle Eff krate ctx} {callOracle : CallSpecOracle Eff krate ctx}
    {argCount : Nat} {Ω₁ : SymState} {post : SymPost}
    {rem : List (ConstExpr × Nat)} {allBranches : List MiniRust.LLBC.Block}
    {arms : List (Int × (SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))))}
    {it_ign : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (harms : SymEvalCanonical krate opaqueAdts ctx sglob dropOracle callOracle argCount Ω₁
      (.intArms rem allBranches arms) post it_ign)
    {n : Int} {d_fb : Nat} (hnone : arms.find? (fun p => p.1 == n) = none) :
    switchTargetIdx rem d_fb (fun c =>
      match constExprMatchInt? c with | some m => m == n | none => false) = d_fb := by
  induction rem generalizing arms it_ign with
  | nil => rfl
  | cons hd tl ih =>
    cases harms with
    | intArmsCons hk _hblk _hbr hrest =>
      rename_i c brIdx k blk it_k it_rest restArms
      simp only [List.find?] at hnone
      have hne : (k == n) = false := by
        cases hkn : (k == n)
        · rfl
        · simp [hkn] at hnone
      simp only [hne] at hnone
      simp only [switchTargetIdx, List.find?, hk, hne]
      exact ih hrest hnone
    | reorgPre htgt => cases htgt
    | stateRelPre htgt => cases htgt
    | postWeaken htgt => cases htgt

private theorem switchSymBool_pred_true :
    (fun c => match constExprMatchInt? c with | some n => (n != 0) == true | none => false) =
    (fun c => match constExprMatchInt? c with | some n => n != 0 | none => false) := by
  funext c; cases constExprMatchInt? c <;> simp

private theorem switchSymBool_pred_false :
    (fun c => match constExprMatchInt? c with | some n => (n != 0) == false | none => false) =
    (fun c => match constExprMatchInt? c with | some n => n == 0 | none => false) := by
  funext c
  cases constExprMatchInt? c with
  | none => rfl
  | some n => cases h : (n == 0) <;> simp [bne, h]

private theorem cons_stmtExits
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    {Ω₁ : SymState} {ss : List MiniRust.LLBC.Statement} {post_c : SymPost}
    {it_ss : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (ih_ss1 : ∀ (fr_r : StackFrame (BasicMem T)) (env_m : SymExecEnv sc.ctx)
      (st_rest : AstState T ctx ci ss) (laPost : LAstPost T GF)
      (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      st_rest.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_r],
                     state := .Enabled, unwind_payloads := ci.up } →
      CharonStmtsExits sc ctx ci TermPost post_c laPost Φ_ex -∗
      CharonSimInvCtrl sc ci TermPost fr_r Ω₁ env_m -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ss env_m) Φ_ex -∗
      LAstWP ctx ci TermPost ci.entryMask ss laPost st_rest)
    (laPost : LAstPost T GF) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonStmtsExits sc ctx ci TermPost post_c laPost Φ_ex ⊢@{IProp GF}
    CharonStmtExits sc ctx ci TermPost ss (post_c.withNormal Ω₁) laPost
      (fun
        | .normal env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ss env₁) Φ_ex
        | .brk d env₁ => Φ_ex (.brk d env₁)
        | .contLoop d env₁ => Φ_ex (.contLoop d env₁)
        | .ret env₁ => Φ_ex (.ret env₁)) := by
  iintro Hex
  isplit
  · iintro %th' %st_rest %hsame_r ⟨%Ω_m, %fr_m, %env_m, %⟨hpm, hth_m, _, _⟩, Hsim_m, Hwp_m⟩
    simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hpm
    subst hpm
    ihave ⟨%fr_r, %hth_r, Hsim_r⟩ := charonSimInvCtrl_sameRuntime (hth_m ▸ hsame_r) $$ Hsim_m
    iapply (ih_ss1 fr_r env_m st_rest laPost Φ_ex hth_r) $$ Hex Hsim_r Hwp_m
  isplit
  · ihave Hr := ctrl_and4_2 $$ Hex
    iintro %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hpr, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
    simp only [SymPost.get_withNormal_ret] at hpr
    iapply Hr $$ %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hpr, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
  isplit
  · ihave Hb := ctrl_and4_3 $$ Hex
    iintro %d %th' ⟨%Ω_b, %fr_b, %env_b, %⟨hpb, hth_b, hat_b, hfn_b, hsort_b⟩, Hsim_b, Hwp_b'⟩
    simp only [SymPost.get_withNormal_brk] at hpb
    iapply Hb $$ %d %th'
    iexists Ω_b, fr_b, env_b
    isplitr; · ipureintro; exact ⟨hpb, hth_b, hat_b, hfn_b, hsort_b⟩
    iframe Hsim_b Hwp_b'
  · ihave Hc := ctrl_and4_4 $$ Hex
    iintro %d %th' ⟨%Ω_c, %fr_c, %env_c, %⟨hpc, hth_c, hat_c, hfn_c, hsort_c⟩, Hsim_c, Hwp_c⟩
    simp only [SymPost.get_withNormal_cont] at hpc
    iapply Hc $$ %d %th'
    iexists Ω_c, fr_c, env_c
    isplitr; · ipureintro; exact ⟨hpc, hth_c, hat_c, hfn_c, hsort_c⟩
    iframe Hsim_c Hwp_c

private theorem consDiverge_stmtExits
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (ss : List MiniRust.LLBC.Statement) (post_d : SymPost)
    (laPost : LAstPost T GF) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CharonStmtsExits sc ctx ci TermPost post_d laPost Φ_ex ⊢@{IProp GF}
    CharonStmtExits sc ctx ci TermPost ss { post_d with normal? := none } laPost Φ_ex := by
  iintro Hex
  isplit
  · iintro %_ %_ _ ⟨%_, %_, %_, %⟨hpm, _⟩, _⟩; simp [SymPost.get] at hpm
  isplit
  · ihave Hr := ctrl_and4_2 $$ Hex
    iintro %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hpr, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
    iapply Hr $$ %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hpr, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
  isplit
  · ihave Hb := ctrl_and4_3 $$ Hex
    iintro %d %th' ⟨%Ω_b, %fr_b, %env_b, %⟨hpb, hth_b, hat_b, hfn_b, hsort_b⟩, Hsim_b, Hwp_b⟩
    iapply Hb $$ %d %th'
    iexists Ω_b, fr_b, env_b
    isplitr; · ipureintro; exact ⟨hpb, hth_b, hat_b, hfn_b, hsort_b⟩
    iframe Hsim_b Hwp_b
  · ihave Hc := ctrl_and4_4 $$ Hex
    iintro %d %th' ⟨%Ω_c, %fr_c, %env_c, %⟨hpc, hth_c, hat_c, hfn_c, hsort_c⟩, Hsim_c, Hwp_c⟩
    iapply Hc $$ %d %th'
    iexists Ω_c, fr_c, env_c
    isplitr; · ipureintro; exact ⟨hpc, hth_c, hat_c, hfn_c, hsort_c⟩
    iframe Hsim_c Hwp_c

/-- Shared loop-body `CharonStmtsExits` builder for `last_loop_loeb_hdr` and `last_loop_div_loeb_hdr`,
    producing `astLoopPost` with zero extra `▷` on outer `cont (d' + 1)`, `brk`, or `ret`. -/
private theorem loopBody_stmtsExits
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (rest : List MiniRust.LLBC.Statement)
    (Ω_inv : SymState) (post_loop : SymPost) (laPost : LAstPost T GF)
    (loopTree : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)))
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (cont Q_brk0 : Thread (BasicMem T) → IProp GF)
    (hbrk0_arm :
      CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s ⊢@{IProp GF}
        ∀ th_brk,
          (charonCtrlAstPost sc ctx ci TermPost (post_loop.enterLoop Ω_inv)
            (fun
              | .normal env' => iprop(▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env') Φ_s)
              | .contLoop 0 env' => iprop(▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env') Φ_s)
              | .brk 0 env' => Φ_s (.normal env')
              | .brk (d + 1) env' => Φ_s (.brk d env')
              | .contLoop (d + 1) env' => Φ_s (.contLoop d env')
              | .ret env' => Φ_s (.ret env'))).brk 0 th_brk -∗
          ⌜AstThreadAtEntry ctx ci th_brk⌝ ∗ Q_brk0 th_brk) :
    let InvLoop : Thread (BasicMem T) → IProp GF := fun th_hdr =>
      iprop(∃ (fr_hdr : StackFrame (BasicMem T)) (env_hdr : SymExecEnv sc.ctx),
        ⌜th_hdr = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_hdr],
                     state := .Enabled, unwind_payloads := ci.up }⌝ ∗
        CharonSimInvCtrl sc ci TermPost fr_hdr Ω_inv env_hdr ∗
        ▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env_hdr) Φ_s ∗
        CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s)
    CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s ∗
      (∀ th_end,
        (∀ th_next, ⌜Thread.SameRuntime th_end th_next ∧ AstThreadAtEntry ctx ci th_next⌝ -∗
          InvLoop th_next) -∗
        cont th_end) ⊢@{IProp GF}
      CharonStmtsExits sc ctx ci TermPost (post_loop.enterLoop Ω_inv)
        (astLoopPost ci laPost cont Q_brk0)
        (fun
          | .normal env' => iprop(▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env') Φ_s)
          | .contLoop 0 env' => iprop(▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env') Φ_s)
          | .brk 0 env' => Φ_s (.normal env')
          | .brk (d + 1) env' => Φ_s (.brk d env')
          | .contLoop (d + 1) env' => Φ_s (.contLoop d env')
          | .ret env' => Φ_s (.ret env')) := by
  intro InvLoop
  iintro ⟨Hex_b, Hback_now⟩
  isplit
  · iintro %th_n ⟨%Ω_n, %fr_n, %env_n, %⟨hp_n, hth_n, _, _⟩, Hsim_n, Hwp_n⟩
    simp only [SymPost.get_enterLoop_normal, Option.some.injEq] at hp_n
    subst hp_n
    dsimp only [astLoopPost]
    iapply Hback_now $$ %th_n
    iintro %th_next %⟨hsame_nx, _⟩
    ihave ⟨%fr_nx, %hth_nx, Hsim_nx⟩ := charonSimInvCtrl_sameRuntime (hth_n ▸ hsame_nx) $$ Hsim_n
    iexists fr_nx, env_n
    isplitr; · ipureintro; exact hth_nx
    iframe Hsim_nx Hwp_n Hex_b
  isplit
  · ihave Hret_i := ctrl_and4_2 $$ Hex_b
    iintro %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hp_r, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
    have hp_r' : post_loop.get .ret = some Ω_r := hp_r
    iapply Hret_i $$ %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hp_r', hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
  isplit
  · iintro %d %th_brk
    cases d with
    | zero =>
      dsimp only [astLoopPost]
      ihave H0 := hbrk0_arm $$ Hex_b
      iapply H0 $$ %th_brk
    | succ d' =>
      ihave Hbrk_i := ctrl_and4_3 $$ Hex_b
      iintro ⟨%Ω_k, %fr_k, %env_k, %⟨hp_k, hth_k, hat_k, hfn_k, hsort_k⟩, Hsim_k, Hwp_k⟩
      simp only [SymPost.get_enterLoop_brk_succ] at hp_k
      dsimp only [astLoopPost]
      iapply Hbrk_i $$ %d' %th_brk
      iexists Ω_k, fr_k, env_k
      isplitr; · ipureintro; exact ⟨hp_k, hth_k, hat_k, hfn_k, hsort_k⟩
      iframe Hsim_k Hwp_k
  · iintro %d %th_c
    cases d with
    | zero =>
      iintro ⟨%Ω_c, %fr_c, %env_c, %⟨hp_c, hth_c, hat_c, _, _⟩, Hsim_c, Hwp_c⟩
      simp only [SymPost.get_enterLoop_cont_zero, Option.some.injEq] at hp_c
      subst hp_c
      dsimp only [astLoopPost]
      isplitr; · ipureintro; exact hat_c
      iapply Hback_now $$ %th_c
      iintro %th_next %⟨hsame_nx, _⟩
      ihave ⟨%fr_nx, %hth_nx, Hsim_nx⟩ := charonSimInvCtrl_sameRuntime (hth_c ▸ hsame_nx) $$ Hsim_c
      iexists fr_nx, env_c
      isplitr; · ipureintro; exact hth_nx
      iframe Hsim_nx Hwp_c Hex_b
    | succ d' =>
      ihave Hcont_i := ctrl_and4_4 $$ Hex_b
      iintro ⟨%Ω_c, %fr_c, %env_c, %⟨hp_c, hth_c, hat_c, hfn_c, hsort_c⟩, Hsim_c, Hwp_c⟩
      simp only [SymPost.get_enterLoop_cont_succ] at hp_c
      dsimp only [astLoopPost]
      iapply Hcont_i $$ %d' %th_c
      iexists Ω_c, fr_c, env_c
      isplitr; · ipureintro; exact ⟨hp_c, hth_c, hat_c, hfn_c, hsort_c⟩
      iframe Hsim_c Hwp_c

@[reducible] private def CharonStmtsSoundProp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (Ω : SymState) (ss : List MiniRust.LLBC.Statement) (post : SymPost)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))) : Prop :=
  ∀ (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (st : AstState T ctx ci ss) (laPost : LAstPost T GF)
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
    st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
              state := .Enabled, unwind_payloads := ci.up } →
    CharonStmtsExits sc ctx ci TermPost post laPost Φ_ex -∗
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Φ_ex -∗
    LAstWP ctx ci TermPost ci.entryMask ss laPost st

@[reducible] private def CharonStmtsHdrProp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (Ω : SymState) (ss : List MiniRust.LLBC.Statement) (post : SymPost)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))) : Prop :=
  stmtsNoStepReturn ctx.sb.argCount ss = false →
    ∀ (fr : StackFrame (BasicMem T))
      (st : AstState T ctx ci ss) (laPost : LAstPost T GF)
      (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonStmtsExits sc ctx ci TermPost post laPost Φ_ex ∗
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Φ_ex) -∗
      LAstWPHdr ctx ci TermPost ci.entryMask ss laPost st

@[reducible] private def CharonSteppingStmtProp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (Ω : SymState) (s : MiniRust.LLBC.Statement) (post : SymPost)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))) : Prop :=
  ∀ (fr : StackFrame (BasicMem T))
    (rest : List MiniRust.LLBC.Statement)
    (st : AstState T ctx ci (s :: rest)) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
    st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
              state := .Enabled, unwind_payloads := ci.up } →
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Φ_s) -∗
    LAstWP ctx ci TermPost ci.entryMask (s :: rest) laPost st

private theorem symEval_assert_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    {Ω₀ Ω₁ : SymState} {data : AssertData} {uw : MiniRust.LLBC.Block}
    {v_c : SymVal} {it_c : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    {post_a : SymPost}
    {it_stmt : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ data.cond v_c (.scalar .Bool) Ω₁ it_c)
    (hpost : post_a.get .cont_normal = some Ω₁)
    (hit_eq : ∀ env_exec, it_stmt env_exec =
      (it_c env_exec >>= fun p =>
        if (cast sc.ctx.carrier_bool p.2) == data.expected then pure (.normal p.1)
        else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
        else Aeneas.ITree.panic)) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω₀ (.Assert data uw) post_a it_stmt := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  let k_ast : SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool) →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    fun p =>
      if (cast sc.ctx.carrier_bool p.2) == data.expected then pure (.normal p.1)
      else if data.onFailureIsUb then Aeneas.ITree.ub "LLBC assert UB"
      else Aeneas.ITree.panic
  iapply (last_assert_may_abort_lupd (ctx := ctx) (ci := ci) (fr := fr) (by rw [hth]; simp)
    (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post_a laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_c env_exec)
          (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (k_ast p) Φ_s))))
  · iintro Hlu %mCond %mmCond %⟨hlow, hinst⟩
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
    iintro ⟨%env_exec, Hex, Hsim0, Hwp0⟩
    ihave Hk0 := ctrl_and4_1 $$ Hex
    icases charonSimInvCtrl_noUb $$ Hsim0 with ⟨%hNoUb, Hsim0_a⟩
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim0_a with ⟨%ret_p, %⟨hget0, hfn_fr, hsort_fr⟩, Hsim0'⟩
    iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (hyps.evalBool_scrut_sound fr st.th hth Ω₀ Ω₁ env_exec data.cond v_c it_c
      mCond mmCond hcond hlow hinst) $$ Hsim0' Hwp0
    iintro %env₁ %a_b _ Hpost_b Hsim1
    by_cases hb : (cast sc.ctx.carrier_bool a_b) = data.expected
    · irevert Hpost_b; simp only [k_ast, hb, beq_self_eq_true, ↓reduceIte]; iintro Hpost_b
      ihave Hpost_b' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env₁) Φ_s $$ Hpost_b
      imod Hpost_b'
      imodintro
      iexists (cast sc.ctx.carrier_bool a_b)
      isplitr; · ipureintro; simp [hb]
      simp only [hb, ↓reduceIte]
      iintro %st' %hsame
      iapply Hk0 $$ %st.th %st' %hsame
      rw [hth]
      iexists Ω₁, fr, env₁
      isplitr; · ipureintro; exact ⟨hpost, rfl, hfn_fr, hsort_fr⟩
      iframe Hsim1 Hpost_b'
    · have hbf : ((cast sc.ctx.carrier_bool a_b) == data.expected) = false := beq_false_of_ne hb
      irevert Hpost_b; simp only [k_ast, hbf, Bool.false_eq_true, ↓reduceIte]; iintro Hpost_b
      by_cases hub : data.onFailureIsUb = true
      · irevert Hpost_b; simp only [hub, ↓reduceIte]; iintro Hpost_b
        ihave HF := wpWith_ub_exfalso_ctrl (sc.MSpecs ci.γt) TermPost hNoUb _ Φ_s $$ Hpost_b
        imod HF with %hf
        exact False.elim hf
      · irevert Hpost_b; simp only [hub, Bool.false_eq_true, ↓reduceIte]; iintro Hpost_b
        ihave Hpost_b' := ctrl_wpWith_panic_fupd (sc.MSpecs ci.γt) TermPost Φ_s $$ Hpost_b
        imod Hpost_b'
        imodintro
        iexists (cast sc.ctx.carrier_bool a_b)
        isplitr; · ipureintro; simp
        simp only [hb, hub, Bool.false_eq_true, ↓reduceIte]
        iexists ret_p
        isplitr; · ipureintro; exact hget0
        inext; iexact Hpost_b'
  · inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex, Hsim0, Hwp⟩
    ihave Hwp0 := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_c env_exec) k_ast Φ_s
      $$ Hwp %(hit_eq env_exec)
    iexists env_exec; iframe Hex Hsim0 Hwp0

private theorem symEval_break_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    {Ω_b : SymState} (d : Nat) {post_b : SymPost}
    (hpost : post_b.get (.brk d) = some Ω_b) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω_b (.Break d) post_b (fun env => pure (.brk d env)) := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  iapply (last_break_later_lupd (ctx := ctx) (ci := ci) (d := d))
  inext
  unfold LUpd1 LUpd
  iintro Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, Hex, Hsim, Hwp⟩
  ihave Hbrk0 := ctrl_and4_3 $$ Hex
  ihave Hwp0 := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.brk d env_exec) Φ_s $$ Hwp
  imod Hwp0
  icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim0⟩
  imodintro
  iframe Hframe' Hpool'
  iintro %th' %⟨hsame, hat'⟩
  ihave ⟨%fr', %hth', Hsim''⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim0
  have hsame_copy := hsame
  rcases hsame_copy with ⟨_, fr1_s, fr2_s, _, h1_s, h2_s, hfn_eq_s, hloc_eq_s, _, _⟩
  have hfr1_eq : fr1_s = fr := by
    have hstk := (Thread.mk.inj (hth.symm.trans h1_s)).1
    have := (List.append_inj' hstk.symm rfl).2; injection this
  have hfr2_eq : fr2_s = fr' := by
    have hstk := (Thread.mk.inj (hth'.symm.trans h2_s)).1
    have := (List.append_inj' hstk.symm rfl).2; injection this
  cases hfr1_eq; cases hfr2_eq
  iapply Hbrk0 $$ %d %th'
  rw [hth']
  iexists Ω_b, fr', env_exec
  isplitr; · ipureintro; exact ⟨hpost, rfl, hth' ▸ hat', hfn_eq_s.trans hfn_fr, hloc_eq_s ▸ hsort_fr⟩
  iframe Hsim'' Hwp0

private theorem symEval_continue_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    {Ω_c : SymState} (d : Nat) {post_c : SymPost}
    (hpost : post_c.get (.cont_loop d) = some Ω_c) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω_c (.Continue d) post_c (fun env => pure (.contLoop d env)) := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  iapply (last_continue_later_lupd (ctx := ctx) (ci := ci) (d := d))
  inext
  unfold LUpd1 LUpd
  iintro Hframe Hpool
  imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, Hex, Hsim, Hwp⟩
  ihave Hcont0 := ctrl_and4_4 $$ Hex
  ihave Hwp0 := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.contLoop d env_exec) Φ_s $$ Hwp
  imod Hwp0
  icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim0⟩
  imodintro
  iframe Hframe' Hpool'
  iintro %th' %⟨hsame, hat'⟩
  ihave ⟨%fr', %hth', Hsim''⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim0
  have hsame_copy := hsame
  rcases hsame_copy with ⟨_, fr1_s, fr2_s, _, h1_s, h2_s, hfn_eq_s, hloc_eq_s, _, _⟩
  have hfr1_eq : fr1_s = fr := by
    have hstk := (Thread.mk.inj (hth.symm.trans h1_s)).1
    have := (List.append_inj' hstk.symm rfl).2; injection this
  have hfr2_eq : fr2_s = fr' := by
    have hstk := (Thread.mk.inj (hth'.symm.trans h2_s)).1
    have := (List.append_inj' hstk.symm rfl).2; injection this
  cases hfr1_eq; cases hfr2_eq
  iapply Hcont0 $$ %d %th'
  rw [hth']
  iexists Ω_c, fr', env_exec
  isplitr; · ipureintro; exact ⟨hpost, rfl, hth' ▸ hat', hfn_eq_s.trans hfn_fr, hloc_eq_s ▸ hsort_fr⟩
  iframe Hsim'' Hwp0

private theorem symEval_switchConcreteBool_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_bool_ty : ∀ data : SwitchData,
      (∃ Ω Ω₁ it_s v_s, EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s) →
      operandTy data.scrutinee = .Scalar .Bool)
    (hswitch_bool_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (b : Bool) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => (n != 0) == b | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data (if b then 1 else 0)]? = some blk)
    {Ω₀ Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
    {v_s : SymVal} {b : Bool} {blk : MiniRust.LLBC.Block} {post_sw : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    {it_br it_stmt : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hscrut : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ data.scrutinee v_s (.scalar .Bool) Ω₁ it_s)
    (hbool : v_s = .bool b)
    (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
      match constExprMatchInt? c with | some n => (n != 0) == b | none => false)]? = some blk)
    (ih_br1 : CharonStmtsSoundProp sc ctx ci TermPost Ω₁ blk.statements post_sw it_br)
    (hit_eq : ∀ env_exec, it_stmt env_exec = (it_s env_exec >>= fun p => it_br p.1)) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω₀ (.Switch data branches) post_sw it_stmt := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  have hbool_ty := hswitch_bool_ty data ⟨Ω₀, Ω₁, it_s, v_s, hscrut⟩
  have hbr_tgt := hswitch_bool_tgt data branches b blk hget
  let Q_join := charonSwitchJoin sc ctx ci TermPost rest post_sw laPost Φ_s
  iapply (last_switch_bool (ctx := ctx) (ci := ci) hbool_ty Q_join
    (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post_sw laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec)
          (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_br p.1) Φ_s))))
  · iintro Hlu %mOp %mmOp %⟨hlow, hinst⟩
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp0⟩
    iapply (hyps.evalBool_scrut_sound fr st.th hth Ω₀ Ω₁ env_exec data.scrutinee v_s it_s
      mOp mmOp hscrut hlow hinst) $$ Hsim0 Hwp0
    iintro %env₁ %a_b %hv Hpost_b Hsim1
    rcases hv with hb_eq | ⟨σ, hsym⟩
    · have hbeq : b = cast sc.ctx.carrier_bool a_b := by
        rw [hbool] at hb_eq; cases hb_eq; rfl
      subst hbeq
      ihave Hex_br := stmtExits_to_switchBranch sc ctx ci TermPost rest post_sw laPost Φ_s $$ Hex0
      iexists (cast sc.ctx.carrier_bool a_b), blk
      isplitr; · ipureintro; exact ⟨rfl, rfl, hbr_tgt⟩
      isplitl [Hsim1 Hpost_b Hex_br]
      · iintro %st_br %hsame
        ihave ⟨%fr_br, %hth_br, Hsim_br⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim1
        iapply (ih_br1 fr_br env₁ st_br (LAstPost.switchBranch Q_join laPost) Φ_s hth_br)
          $$ Hex_br Hsim_br Hpost_b
      · iintro %th_br %st_rest %hsame_r ⟨HQ, Hk0⟩
        iapply Hk0 $$ %th_br %st_rest %hsame_r HQ
    · rw [hbool] at hsym; cases hsym
  · inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp⟩
    ihave Hwp0 := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_s env_exec)
      (fun p => it_br p.1) Φ_s $$ Hwp %(hit_eq env_exec)
    iexists env_exec; iframe Hex0 Hsim0 Hwp0

private theorem symEval_switchSymBool_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_bool_ty : ∀ data : SwitchData,
      (∃ Ω Ω₁ it_s v_s, EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s) →
      operandTy data.scrutinee = .Scalar .Bool)
    (hswitch_bool_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (b : Bool) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => (n != 0) == b | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data (if b then 1 else 0)]? = some blk)
    {Ω₀ Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
    {σ : SymId} {blkT blkF : MiniRust.LLBC.Block} {post_sw : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    {it_T it_F it_stmt : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hscrut : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ data.scrutinee (.sym σ (.scalar .Bool)) (.scalar .Bool) Ω₁ it_s)
    (hgetT : branches[switchTargetIdx data.branches data.fallback (fun c =>
      match constExprMatchInt? c with | some n => n != 0 | none => false)]? = some blkT)
    (hgetF : branches[switchTargetIdx data.branches data.fallback (fun c =>
      match constExprMatchInt? c with | some n => n == 0 | none => false)]? = some blkF)
    (ihT1 : CharonStmtsSoundProp sc ctx ci TermPost Ω₁ blkT.statements post_sw it_T)
    (ihF1 : CharonStmtsSoundProp sc ctx ci TermPost Ω₁ blkF.statements post_sw it_F)
    (hit_eq : ∀ env_exec, it_stmt env_exec =
      (it_s env_exec >>= fun p => if cast sc.ctx.carrier_bool p.2 then it_T p.1 else it_F p.1)) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω₀ (.Switch data branches) post_sw it_stmt := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  have hbool_ty := hswitch_bool_ty data ⟨Ω₀, Ω₁, it_s, .sym σ (.scalar .Bool), hscrut⟩
  have hT_tgt := hswitch_bool_tgt data branches true blkT (by rw [switchSymBool_pred_true]; exact hgetT)
  have hF_tgt := hswitch_bool_tgt data branches false blkF (by rw [switchSymBool_pred_false]; exact hgetF)
  let Q_join := charonSwitchJoin sc ctx ci TermPost rest post_sw laPost Φ_s
  let k_sb : SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool) →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    fun p => if cast sc.ctx.carrier_bool p.2 then it_T p.1 else it_F p.1
  iapply (last_switch_bool (ctx := ctx) (ci := ci) hbool_ty Q_join
    (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post_sw laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec)
          (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (k_sb p) Φ_s))))
  · iintro Hlu %mOp %mmOp %⟨hlow, hinst⟩
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp0⟩
    iapply (hyps.evalBool_scrut_sound fr st.th hth Ω₀ Ω₁ env_exec data.scrutinee
      (.sym σ (.scalar .Bool)) it_s mOp mmOp hscrut hlow hinst) $$ Hsim0 Hwp0
    iintro %env₁ %a_b _ Hpost_b Hsim1
    ihave Hex_br := stmtExits_to_switchBranch sc ctx ci TermPost rest post_sw laPost Φ_s $$ Hex0
    cases hb_val : cast sc.ctx.carrier_bool a_b
    · irevert Hpost_b; simp only [k_sb, hb_val, Bool.false_eq_true, ↓reduceIte]; iintro Hpost_b
      iexists false, blkF
      isplitr; · ipureintro; exact ⟨rfl, trivial, hF_tgt⟩
      isplitl [Hsim1 Hpost_b Hex_br]
      · iintro %st_br %hsame
        ihave ⟨%fr_br, %hth_br, Hsim_br⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim1
        iapply (ihF1 fr_br env₁ st_br (LAstPost.switchBranch Q_join laPost) Φ_s hth_br)
          $$ Hex_br Hsim_br Hpost_b
      · iintro %th_br %st_rest %hsame_r ⟨HQ, Hk0⟩
        iapply Hk0 $$ %th_br %st_rest %hsame_r HQ
    · irevert Hpost_b; simp only [k_sb, hb_val, ↓reduceIte]; iintro Hpost_b
      iexists true, blkT
      isplitr; · ipureintro; exact ⟨rfl, trivial, hT_tgt⟩
      isplitl [Hsim1 Hpost_b Hex_br]
      · iintro %st_br %hsame
        ihave ⟨%fr_br, %hth_br, Hsim_br⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim1
        iapply (ihT1 fr_br env₁ st_br (LAstPost.switchBranch Q_join laPost) Φ_s hth_br)
          $$ Hex_br Hsim_br Hpost_b
      · iintro %th_br %st_rest %hsame_r ⟨HQ, Hk0⟩
        iapply Hk0 $$ %th_br %st_rest %hsame_r HQ
  · inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp⟩
    ihave Hwp0 := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_s env_exec) k_sb Φ_s
      $$ Hwp %(hit_eq env_exec)
    iexists env_exec; iframe Hex0 Hsim0 Hwp0

private theorem symEval_switchInt_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_int_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (iv : Int) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == iv | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data iv]? = some blk)
    (hswitch_int_nodup : ∀ (data : SwitchData) (c : ConstExpr) (brIdx : Nat) (k : Int) (blk : MiniRust.LLBC.Block)
        (branches : List MiniRust.LLBC.Block),
      (c, brIdx) ∈ data.branches → constExprMatchInt? c = some k → branches[brIdx]? = some blk →
      branches[switchTargetIdx data.branches data.fallback (fun c' =>
        match constExprMatchInt? c' with | some n => n == k | none => false)]? = some blk)
    {Ω₀ Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
    {v_s : SymVal} {ity : IntegerTy} {post_sw : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity)))}
    {it_arms : List (Int × (SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))))}
    {it_arms_ign it_def it_stmt : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    {blk_d : MiniRust.LLBC.Block}
    (hscrut : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ data.scrutinee v_s (.scalar (.Integer ity)) Ω₁ it_s)
    (harms : SymEvalCanonical krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount Ω₁
      (.intArms data.branches branches it_arms) post_sw it_arms_ign)
    (hget_d : branches[data.fallback]? = some blk_d)
    (ih_arms : ∀ (k : Int) (it_k : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))),
      (k, it_k) ∈ it_arms →
      ∃ c brIdx blk, constExprMatchInt? c = some k ∧ (c, brIdx) ∈ data.branches ∧ branches[brIdx]? = some blk ∧
        CharonStmtsSoundProp sc ctx ci TermPost Ω₁ blk.statements post_sw it_k)
    (ih_def1 : CharonStmtsSoundProp sc ctx ci TermPost Ω₁ blk_d.statements post_sw it_def)
    (hit_eq : ∀ env_exec, it_stmt env_exec =
      (it_s env_exec >>= fun p =>
        match carrierToScalarVal? sc.ctx (.Integer ity) p.2 with
        | some sv =>
          match sv.intVal? with
          | some n =>
            match it_arms.find? (fun p => p.1 == n) with
            | some (_, it_k) => it_k p.1
            | none => it_def p.1
          | none => Aeneas.ITree.ub "non-integer scalar in switchInt"
        | none => Aeneas.ITree.ub "invalid scalar carrier in switchInt")) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω₀ (.Switch data branches) post_sw it_stmt := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  let Q_join := charonSwitchJoin sc ctx ci TermPost rest post_sw laPost Φ_s
  let k_si : SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity)) →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    fun p =>
      match carrierToScalarVal? sc.ctx (.Integer ity) p.2 with
      | some sv =>
        match sv.intVal? with
        | some n =>
          match it_arms.find? (fun p => p.1 == n) with
          | some (_, it_k) => it_k p.1
          | none => it_def p.1
        | none => Aeneas.ITree.ub "non-integer scalar in switchInt"
      | none => Aeneas.ITree.ub "invalid scalar carrier in switchInt"
  iapply (last_switch (ctx := ctx) (ci := ci) Q_join
    (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post_sw laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec)
          (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (k_si p) Φ_s))))
  · iintro Hlu %mScrut %mmScrut %⟨hlow, hinst⟩
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp0⟩
    iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (hyps.evalIntOrChar_scrut_sound fr st.th hth Ω₀ Ω₁ env_exec data.scrutinee v_s ity
      it_s mScrut mmScrut hscrut hlow hinst) $$ Hsim0 Hwp0
    iintro %env₁ %a_i %sv %n %⟨hcsv, hsv⟩ Hpost_i Hsim1 %ty_m
    ihave Hex_br := stmtExits_to_switchBranch sc ctx ci TermPost rest post_sw laPost Φ_s $$ Hex0
    irevert Hpost_i; simp only [k_si, hcsv, hsv]; iintro Hpost_i
    cases hfind : it_arms.find? (fun p => p.1 == n) with
    | some p_arm =>
      rcases p_arm with ⟨k_arm, it_k⟩
      have hk_eq : k_arm = n := find_fst_eq hfind
      subst hk_eq
      obtain ⟨c_k, brIdx_k, blk_k, hck, hmem_k, hblk_k, ih_k⟩ :=
        ih_arms k_arm it_k (find_intArm_mem hfind)
      have hbr_tgt := hswitch_int_tgt data branches k_arm blk_k
        (hswitch_int_nodup data c_k brIdx_k k_arm blk_k branches hmem_k hck hblk_k)
      imodintro
      iexists k_arm, blk_k
      isplitr; · ipureintro; exact ⟨rfl, hbr_tgt⟩
      isplitl [Hsim1 Hpost_i Hex_br]
      · iintro %st_br %hsame
        ihave ⟨%fr_br, %hth_br, Hsim_br⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim1
        iapply (ih_k fr_br env₁ st_br (LAstPost.switchBranch Q_join laPost) Φ_s hth_br)
          $$ Hex_br Hsim_br Hpost_i
      · iintro %th_br %st_rest %hsame_r ⟨HQ, Hk0⟩
        iapply Hk0 $$ %th_br %st_rest %hsame_r HQ
    | none =>
      have hfb_idx := intArms_find_none_of_not_mem harms (d_fb := data.fallback) hfind
      have hdef_tgt := hswitch_int_tgt data branches n blk_d (by rw [hfb_idx]; exact hget_d)
      imodintro
      iexists n, blk_d
      isplitr; · ipureintro; exact ⟨rfl, hdef_tgt⟩
      isplitl [Hsim1 Hpost_i Hex_br]
      · iintro %st_br %hsame
        ihave ⟨%fr_br, %hth_br, Hsim_br⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim1
        iapply (ih_def1 fr_br env₁ st_br (LAstPost.switchBranch Q_join laPost) Φ_s hth_br)
          $$ Hex_br Hsim_br Hpost_i
      · iintro %th_br %st_rest %hsame_r ⟨HQ, Hk0⟩
        iapply Hk0 $$ %th_br %st_rest %hsame_r HQ
  · inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp⟩
    ihave Hwp0 := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_s env_exec) k_si Φ_s
      $$ Hwp %(hit_eq env_exec)
    iexists env_exec; iframe Hex0 Hsim0 Hwp0

private theorem symEval_switchEnumConcrete_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_int_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (iv : Int) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == iv | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data iv]? = some blk)
    (hswitch_enum_ty : ∀ (data : SwitchData) (pl : MiniRust.LLBC.Place),
      data.scrutinee = .Copy pl → isEnumPlaceTy ctx.krate pl.ty = true)
    (hswitch_enum_m : ∀ (p : MiniRust.LLBC.Place) ptId mPt,
      TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = .Enum variants dt d sz al)
    {Ω₀ Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
    {pl : MiniRust.LLBC.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal}
    {adtTy : SymTy} {blk : MiniRust.LLBC.Block} {post_sw : SymPost}
    {it_br it_stmt : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hcopy : data.scrutinee = .Copy pl)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy)
    (hget : branches[switchTargetIdx data.branches data.fallback (fun c =>
      match constExprMatchInt? c with | some n => n == disc | none => false)]? = some blk)
    (ih_br1 : CharonStmtsSoundProp sc ctx ci TermPost Ω₁ blk.statements post_sw it_br)
    (hit_eq : ∀ env_exec, it_stmt env_exec = (it_pl env_exec >>= it_br)) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω₀ (.Switch data branches) post_sw it_stmt := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  have henum_ty := hswitch_enum_ty data pl hcopy
  have hbr_tgt := hswitch_int_tgt data branches disc blk hget
  let Q_join := charonSwitchJoin sc ctx ci TermPost rest post_sw laPost Φ_s
  iapply (last_switch_enum_val (ctx := ctx) (ci := ci) (isMove := false) hcopy henum_ty
    (hswitch_enum_m pl) Q_join
    (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post_sw laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec)
          (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_br env₁) Φ_s))))
  · iintro Hlu %mPlace %mmPlace %⟨hpl, hpi⟩
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp0⟩
    iapply (hyps.evalEnumDiscr_concrete_sound fr st.th hth Ω₀ Ω₁ env_exec pl sp t tyId vid disc
      fs adtTy it_pl mPlace mmPlace hexpr hbounds hres hread hpl hpi) $$ Hsim0 Hwp0
    iintro %env₁ Hpost_e Hsim1 %ty_m
    ihave Hex_br := stmtExits_to_switchBranch sc ctx ci TermPost rest post_sw laPost Φ_s $$ Hex0
    iexists disc, blk
    isplitr; · ipureintro; exact ⟨rfl, hbr_tgt⟩
    isplitl [Hsim1 Hpost_e Hex_br]
    · iintro %st_br %hsame
      ihave ⟨%fr_br, %hth_br, Hsim_br⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim1
      iapply (ih_br1 fr_br env₁ st_br (LAstPost.switchBranch Q_join laPost) Φ_s hth_br)
        $$ Hex_br Hsim_br Hpost_e
    · iintro %th_br %st_rest %hsame_r ⟨HQ, Hk0⟩
      iapply Hk0 $$ %th_br %st_rest %hsame_r HQ
  · inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp⟩
    ihave Hwp0 := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_pl env_exec) it_br Φ_s
      $$ Hwp %(hit_eq env_exec)
    iexists env_exec; iframe Hex0 Hsim0 Hwp0

private theorem symEval_switchEnumSym_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_int_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (iv : Int) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == iv | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data iv]? = some blk)
    (hswitch_enum_ty : ∀ (data : SwitchData) (pl : MiniRust.LLBC.Place),
      data.scrutinee = .Copy pl → isEnumPlaceTy ctx.krate pl.ty = true)
    (hswitch_enum_m : ∀ (p : MiniRust.LLBC.Place) ptId mPt,
      TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = .Enum variants dt d sz al)
    {Ω₀ Ω₁ : SymState} {data : SwitchData} {branches : List MiniRust.LLBC.Block}
    {pl : MiniRust.LLBC.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_scrut : SymHole} {tyId : TypeDeclId}
    {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {enumBranches : List ExpandEnumBranch}
    {it_arms : List (Int × (List (Σ τ : SymTy, sc.ctx.carrier τ) →
      SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))))}
    {post_sw : SymPost}
    {it_stmt : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hcopy : data.scrutinee = .Copy pl)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp)
    (hres : ResolvePlace Ω₁ sp h_scrut)
    (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
      h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hexp : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches)
    (ih_arms : ∀ (d : Int) (it_fn : List (Σ τ : SymTy, sc.ctx.carrier τ) →
        SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))),
      (d, it_fn) ∈ it_arms →
      ∃ (br : ExpandEnumBranch) (blk : MiniRust.LLBC.Block),
        br ∈ enumBranches ∧ br.disc = d ∧
        branches[switchTargetIdx data.branches data.fallback (fun c =>
          match constExprMatchInt? c with | some n => n == br.disc | none => false)]? = some blk ∧
        ∀ (fieldVals : List (Σ τ : SymTy, sc.ctx.carrier τ))
          (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
          (Γ_br : SymValEnv sc.ctx)
          (st_br : AstState T ctx ci blk.statements) (laPost : LAstPost T GF)
          (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
          bindSymPairsTyped? sc.ctx br.fields fieldVals env_exec.vals = some Γ_br →
          st_br.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                       state := .Enabled, unwind_payloads := ci.up } →
          CharonStmtsExits sc ctx ci TermPost post_sw laPost Φ_ex -∗
          CharonSimInvCtrl sc ci TermPost fr br.state (env_exec.withVals (fun _ => Γ_br)) -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_fn fieldVals env_exec) Φ_ex -∗
          LAstWP ctx ci TermPost ci.entryMask blk.statements laPost st_br)
    (hit_eq : ∀ env_exec, it_stmt env_exec =
      (it_pl env_exec >>= fun env₁ =>
        match env₁.vals σ (.adt tyId rs ts cs trs) with
        | none => Aeneas.ITree.ub "missing sym enum"
        | some a_enum =>
          match sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum with
          | none => Aeneas.ITree.ub "invalid enum variant"
          | some (_vid, d, ⟨fieldTys, tup⟩) =>
            let env₁' := match h_scrut.read? Ω₁ with
              | some (.symB _ _) =>
                match enumBranches.find? (fun br => br.disc == d) with
                | some br =>
                  prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁
                | none => env₁
              | _ => env₁
            match it_arms.find? (fun p => p.1 == d) with
            | some (_, it_br_fn) => it_br_fn (unpackRightProd sc.ctx fieldTys tup) env₁'
            | none => Aeneas.ITree.ub "missing sym enum arm")) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω₀ (.Switch data branches) post_sw it_stmt := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  have henum_ty := hswitch_enum_ty data pl hcopy
  let Q_join := charonSwitchJoin sc ctx ci TermPost rest post_sw laPost Φ_s
  let k_se : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    fun env₁ =>
      match env₁.vals σ (.adt tyId rs ts cs trs) with
      | none => Aeneas.ITree.ub "missing sym enum"
      | some a_enum =>
        match sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum with
        | none => Aeneas.ITree.ub "invalid enum variant"
        | some (_vid, d, ⟨fieldTys, tup⟩) =>
          let env₁' := match h_scrut.read? Ω₁ with
            | some (.symB _ _) =>
              match enumBranches.find? (fun br => br.disc == d) with
              | some br =>
                prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁
              | none => env₁
            | _ => env₁
          match it_arms.find? (fun p => p.1 == d) with
          | some (_, it_br_fn) => it_br_fn (unpackRightProd sc.ctx fieldTys tup) env₁'
          | none => Aeneas.ITree.ub "missing sym enum arm"
  iapply (last_switch_enum_val (ctx := ctx) (ci := ci) (isMove := false) hcopy henum_ty
    (hswitch_enum_m pl) Q_join
    (LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post_sw laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec)
          (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (k_se env₁) Φ_s))))
  · iintro Hlu %mPlace %mmPlace %⟨hpl, hpi⟩
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hlu
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp0⟩
    icases charonSimInvCtrl_noUb $$ Hsim0 with ⟨%hNoUb, Hsim0'⟩
    iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (hyps.expandSymEnum_sound fr st.th hth Ω₀ Ω₁ env_exec pl sp h_scrut tyId σ rs ts cs trs
      enumBranches it_pl mPlace mmPlace hexpr hbounds hres hread hexp hpl hpi) $$ Hsim0' Hwp0
    iintro %env₁ %a_enum %vid %d %⟨fieldTys, tup⟩ %br %Γ_br
      %⟨hval_e, hunp, hfind_br, _hmem_br, _hdisc_br, huniq_br, hbind_br⟩ Hpost_e' Hsim_br %ty_m
    irevert Hpost_e'; simp only [k_se, hval_e, hunp]; iintro Hpost_e'
    cases hfind_arm : it_arms.find? (fun p => p.1 == d) with
    | none =>
      ihave HF := wpWith_ub_exfalso_ctrl (sc.MSpecs ci.γt) TermPost hNoUb _ Φ_s $$ Hpost_e'
      imod HF with %hf
      exact False.elim hf
    | some p_arm =>
      rcases p_arm with ⟨d_arm, it_br_fn⟩
      have hd_eq : d_arm = d := find_fst_eq hfind_arm
      subst hd_eq
      obtain ⟨br', blk', hmem_br', hdisc', hblk', ih_br'⟩ :=
        ih_arms d_arm it_br_fn (find_intArm_mem hfind_arm)
      have hbr_eq : br' = br := huniq_br br' hmem_br' hdisc'
      subst hbr_eq
      have hbr_tgt := hswitch_int_tgt data branches br'.disc blk' hblk'
      rw [hdisc'] at hbr_tgt
      ihave Hex_br := stmtExits_to_switchBranch sc ctx ci TermPost rest post_sw laPost Φ_s $$ Hex0
      imodintro
      iexists d_arm, blk'
      isplitr; · ipureintro; exact ⟨rfl, hbr_tgt⟩
      isplitl [Hsim_br Hpost_e' Hex_br]
      · iintro %st_br %hsame
        ihave ⟨%fr_br, %hth_br, Hsim_br'⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame) $$ Hsim_br
        cases hread_s : h_scrut.read? Ω₁ with
        | some v_s =>
          cases v_s with
          | symB _ _ =>
            simp only [hread_s] at hbind_br
            irevert Hpost_e'; simp only [hfind_br]; iintro Hpost_e'
            iapply (ih_br' (unpackRightProd sc.ctx fieldTys tup) fr_br _ Γ_br st_br
              (LAstPost.switchBranch Q_join laPost) Φ_s hbind_br hth_br)
              $$ Hex_br Hsim_br' Hpost_e'
          | _ =>
            simp only [hread_s] at hbind_br
            iapply (ih_br' (unpackRightProd sc.ctx fieldTys tup) fr_br _ Γ_br st_br
              (LAstPost.switchBranch Q_join laPost) Φ_s hbind_br hth_br)
              $$ Hex_br Hsim_br' Hpost_e'
        | none =>
          simp only [hread_s] at hbind_br
          iapply (ih_br' (unpackRightProd sc.ctx fieldTys tup) fr_br _ Γ_br st_br
            (LAstPost.switchBranch Q_join laPost) Φ_s hbind_br hth_br)
            $$ Hex_br Hsim_br' Hpost_e'
      · iintro %th_br %st_rest %hsame_r ⟨HQ, Hk0⟩
        iapply Hk0 $$ %th_br %st_rest %hsame_r HQ
  · inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex0, Hsim0, Hwp⟩
    ihave Hwp0 := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_pl env_exec) k_se Φ_s
      $$ Hwp %(hit_eq env_exec)
    iexists env_exec; iframe Hex0 Hsim0 Hwp0

private theorem symEval_loop_case
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hbrk_reach : ∀ {body : MiniRust.LLBC.Block} {Ω_inv : SymState} {post : SymPost}
        {it_body : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))},
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body →
      stmtsReachableBreakDepth 0 body.statements = true ∨
        (post.enterLoop Ω_inv).get (.brk 0) = none)
    {Ω₀ Ω_inv : SymState} {body : MiniRust.LLBC.Block} {post_loop : SymPost}
    {xf_init : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {it_body it_stmt : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hinit : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₀ Ω_inv xf_init)
    (hbody : SymEvalCanonical krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
      Ω_inv (.stmts body.statements) (post_loop.enterLoop Ω_inv) it_body)
    (ih_body : CharonStmtsSoundProp sc ctx ci TermPost Ω_inv body.statements (post_loop.enterLoop Ω_inv) it_body ∧
      CharonStmtsHdrProp sc ctx ci TermPost Ω_inv body.statements (post_loop.enterLoop Ω_inv) it_body)
    (hit_eq : ∀ env_exec, it_stmt env_exec =
      (xf_init env_exec >>= _root_.Aeneas.ITree.loop (symLoopStep it_body))) :
    CharonSteppingStmtProp sc ctx ci TermPost Ω₀ (.Loop body) post_loop it_stmt := by
  intro fr rest st laPost Φ_s hth
  iintro Hupd
  let loopTree : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)) :=
    _root_.Aeneas.ITree.loop (symLoopStep it_body)
  let Φ_body : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun
    | .normal env' => iprop(▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env') Φ_s)
    | .contLoop 0 env' => iprop(▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env') Φ_s)
    | .brk 0 env' => Φ_s (.normal env')
    | .brk (d + 1) env' => Φ_s (.brk d env')
    | .contLoop (d + 1) env' => Φ_s (.contLoop d env')
    | .ret env' => Φ_s (.ret env')
  have hupd_init :
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s ∗
          CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_stmt env_exec) Φ_s) ⊢@{IProp GF}
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_inv : SymExecEnv sc.ctx,
          CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s ∗
          CharonSimInvCtrl sc ci TermPost fr Ω_inv env_inv ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env_inv) Φ_s) := by
    iintro Hlu; inext
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
    iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
    ihave Hwp_init := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf_init env_exec) loopTree Φ_s
      $$ Hwp %(hit_eq env_exec)
    ihave Hupd_r := hyps.stateRel_sound fr env_exec _ hinit $$ Hsim Hwp_init
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hex] Hupd_r
    iintro ⟨%env_inv, Hwp_l, Hsim_inv⟩
    iexists env_inv; iframe Hex Hsim_inv Hwp_l
  ihave Hupd_inv := hupd_init $$ Hupd
  cases hnsr : stmtsNoStepReturn ctx.sb.argCount body.statements
  · let InvLoop : Thread (BasicMem T) → IProp GF := fun th_hdr =>
      iprop(∃ (fr_hdr : StackFrame (BasicMem T)) (env_hdr : SymExecEnv sc.ctx),
        ⌜th_hdr = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_hdr],
                     state := .Enabled, unwind_payloads := ci.up }⌝ ∗
        CharonSimInvCtrl sc ci TermPost fr_hdr Ω_inv env_hdr ∗
        ▷ wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env_hdr) Φ_s ∗
        CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s)
    let Q_after := charonSwitchJoin sc ctx ci TermPost rest post_loop laPost Φ_s
    rcases hbrk_reach hbody.toSymEval with hbrk0 | hnoBrk
    · iapply (last_loop_loeb_hdr (ctx := ctx) (ci := ci) hbrk0 InvLoop Q_after
        iprop(∃ env_inv : SymExecEnv sc.ctx,
          CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s ∗
          CharonSimInvCtrl sc ci TermPost fr Ω_inv env_inv ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env_inv) Φ_s)) $$ [Hupd_inv]
      · iintro ⟨%env_inv, Hex_i, Hsim_i, Hwp_i⟩
        isplitl [Hex_i Hsim_i Hwp_i]
        · iintro %th0 %⟨hsame0, _⟩
          ihave ⟨%fr0, %hth0, Hsim0⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame0) $$ Hsim_i
          iexists fr0, env_inv
          isplitr; · ipureintro; exact hth0
          isplitl [Hsim0]; · iexact Hsim0
          isplitl [Hwp_i]; · inext; iexact Hwp_i
          iexact Hex_i
        isplitr
        · imodintro
          iintro %st_b %cont %_ ⟨%fr_b, %env_b, %hth_b, Hsim_b, Hwp_later, Hex_b⟩ Hback
          iapply (ih_body.2 hnsr fr_b st_b (astLoopPost ci laPost cont Q_after) Φ_body hth_b)
          inext
          iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
          ihave Hwp_body0 := wpWith_loopTree_unfold (sc.MSpecs ci.γt) TermPost it_body loopTree env_b Φ_s
            $$ Hwp_later %rfl %rfl
          ihave Hwp_body := wpWith_mono_pm (sc.MSpecs ci.γt) TermPost (it_body env_b) _ Φ_body
            (fun ex => by
              cases ex with
              | normal _ | ret _ => iintro H; iexact H
              | brk d _ | contLoop d _ => cases d <;> (iintro H; iexact H)) $$ Hwp_body0
          ihave Hex_body := loopBody_stmtsExits sc ctx ci TermPost rest Ω_inv post_loop laPost
            loopTree Φ_s cont Q_after
            (by
              iintro Hex_a %th_brk ⟨%Ω_k, %fr_k, %env_k, %⟨hp_k, hth_k, hat_k, hfn_k, hsort_k⟩, Hsim_k, Hwp_k⟩
              ihave Hk_i := ctrl_and4_1 $$ Hex_a
              simp only [SymPost.get_enterLoop_brk_zero] at hp_k
              isplitr; · ipureintro; exact hat_k
              isplitr [Hk_i]
              · iexists Ω_k, fr_k, env_k
                isplitr; · ipureintro; exact ⟨hp_k, hth_k, hfn_k, hsort_k⟩
                iframe Hsim_k Hwp_k
              · iexact Hk_i)
            $$ [Hex_b Hback]
          · iframe Hex_b Hback
          · iexists env_b; iframe Hex_body Hsim_b Hwp_body
        · iintro %th_brk %st_rest %hsame_r ⟨HQ, Hk0⟩
          iapply Hk0 $$ %th_brk %st_rest %hsame_r HQ
      · iexact Hupd_inv
    · iapply (last_loop_div_loeb_hdr (ctx := ctx) (ci := ci) InvLoop
        iprop(∃ env_inv : SymExecEnv sc.ctx,
          CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s ∗
          CharonSimInvCtrl sc ci TermPost fr Ω_inv env_inv ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env_inv) Φ_s)) $$ [Hupd_inv]
      · iintro ⟨%env_inv, Hex_i, Hsim_i, Hwp_i⟩
        isplitl [Hex_i Hsim_i Hwp_i]
        · iintro %th0 %⟨hsame0, _⟩
          ihave ⟨%fr0, %hth0, Hsim0⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame0) $$ Hsim_i
          iexists fr0, env_inv
          isplitr; · ipureintro; exact hth0
          isplitl [Hsim0]; · iexact Hsim0
          isplitl [Hwp_i]; · inext; iexact Hwp_i
          iexact Hex_i
        · imodintro
          iintro %st_b %cont %_ ⟨%fr_b, %env_b, %hth_b, Hsim_b, Hwp_later, Hex_b⟩ Hback
          iapply (ih_body.2 hnsr fr_b st_b (astLoopPost ci laPost cont (fun _ => iprop(False))) Φ_body hth_b)
          inext
          iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
          ihave Hwp_body0 := wpWith_loopTree_unfold (sc.MSpecs ci.γt) TermPost it_body loopTree env_b Φ_s
            $$ Hwp_later %rfl %rfl
          ihave Hwp_body := wpWith_mono_pm (sc.MSpecs ci.γt) TermPost (it_body env_b) _ Φ_body
            (fun ex => by
              cases ex with
              | normal _ | ret _ => iintro H; iexact H
              | brk d _ | contLoop d _ => cases d <;> (iintro H; iexact H)) $$ Hwp_body0
          ihave Hex_body := loopBody_stmtsExits sc ctx ci TermPost rest Ω_inv post_loop laPost
            loopTree Φ_s cont (fun _ => iprop(False))
            (by
              iintro _ %_ ⟨%Ω_k, %_, %_, %⟨hp_k, _⟩, _⟩
              rw [hnoBrk] at hp_k; cases hp_k)
            $$ [Hex_b Hback]
          · iframe Hex_b Hback
          · iexists env_b; iframe Hex_body Hsim_b Hwp_body
      · iexact Hupd_inv
  · let Φ_ret : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun
      | .ret env' => Φ_s (.ret env')
      | _ => iprop(False)
    iapply (last_loop_once_lupd (ctx := ctx) (ci := ci)
      iprop(∃ env_inv : SymExecEnv sc.ctx,
        CharonStmtExits sc ctx ci TermPost rest post_loop laPost Φ_s ∗
        CharonSimInvCtrl sc ci TermPost fr Ω_inv env_inv ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (loopTree env_inv) Φ_s)) $$ [Hupd_inv]
    · iintro ⟨%env_inv, Hex_i, Hsim_i, Hwp_i⟩ %st_b %⟨hsame_b, _⟩
      ihave ⟨%fr_b, %hth_b, Hsim_b⟩ := charonSimInvCtrl_sameRuntime (hth ▸ hsame_b) $$ Hsim_i
      ihave Hwp_body0 := wpWith_loopTree_unfold (sc.MSpecs ci.γt) TermPost it_body loopTree env_inv Φ_s
        $$ Hwp_i %rfl %rfl
      ihave Hwp_ret := wpWith_noStepReturn_only_ret_aux (sc.MSpecs ci.γt) TermPost hbody env_inv _ Φ_ret
        rfl hnsr (fun _ => .rfl) $$ Hwp_body0
      iapply (ih_body.1 fr_b env_inv st_b
        (astLoopPost ci laPost (fun _ => iprop(False)) (fun _ => iprop(False))) Φ_ret hth_b)
        $$ [Hex_i] Hsim_b Hwp_ret
      isplit
      · iintro %_ ⟨%_, %_, %_, %_, _, Hf⟩; iexfalso; iexact Hf
      isplit
      · ihave Hret_i := ctrl_and4_2 $$ Hex_i
        iintro %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hp_r, hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
        have hp_r' : post_loop.get .ret = some Ω_r := hp_r
        iapply Hret_i $$ %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hp_r', hth_r, hfn_r, hsort_r⟩ Hsim_r Hwp_r
      isplit
      · iintro %_ %_ ⟨%_, %_, %_, %_, _, Hf⟩; iexfalso; iexact Hf
      · iintro %_ %_ ⟨%_, %_, %_, %_, _, Hf⟩; iexfalso; iexact Hf
    · iexact Hupd_inv

/-- Primary `M60` structural soundness theorem over `SymEvalCanonical`:
    proves every statement/list/control constructor (`switchConcreteBool`, `switchSymBool`,
    `switchInt` for `Integer` & `Char`, `switchEnumConcrete`, `switchEnumSym`, `.tau`-`loop`
    closed directly by structural induction `ih_body` with zero `hloop_later`,
    `break`, `continue`, `return`, `assert`, `panic*`, `undefinedBehavior`, `reorgPre`,
    `stateRelPre`, `postWeaken`, `cons`, `consDiverge`, `nil`), delegating basic/drop/call
    leaves to `ControlLeafHyps`. -/
theorem symEval_sound
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_bool_ty : ∀ data : SwitchData,
      (∃ Ω Ω₁ it_s v_s, EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s) →
      operandTy data.scrutinee = .Scalar .Bool)
    (hswitch_bool_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (b : Bool) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => (n != 0) == b | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data (if b then 1 else 0)]? = some blk)
    (hswitch_int_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (iv : Int) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == iv | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data iv]? = some blk)
    (hswitch_int_nodup : ∀ (data : SwitchData) (c : ConstExpr) (brIdx : Nat) (k : Int) (blk : MiniRust.LLBC.Block)
        (branches : List MiniRust.LLBC.Block),
      (c, brIdx) ∈ data.branches → constExprMatchInt? c = some k → branches[brIdx]? = some blk →
      branches[switchTargetIdx data.branches data.fallback (fun c' =>
        match constExprMatchInt? c' with | some n => n == k | none => false)]? = some blk)
    (hswitch_enum_ty : ∀ (data : SwitchData) (pl : MiniRust.LLBC.Place),
      data.scrutinee = .Copy pl → isEnumPlaceTy ctx.krate pl.ty = true)
    (hswitch_enum_m : ∀ (p : MiniRust.LLBC.Place) ptId mPt,
      TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = .Enum variants dt d sz al)
    (hbrk_reach : ∀ {body : MiniRust.LLBC.Block} {Ω_inv : SymState} {post : SymPost}
        {it_body : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))},
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body →
      stmtsReachableBreakDepth 0 body.statements = true ∨
        (post.enterLoop Ω_inv).get (.brk 0) = none) :
    ∀ {Ω : SymState} {tgt : SymEvalTarget sc.ctx} {post : SymPost}
      {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))},
      SymEvalCanonical krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω tgt post it →
      match tgt with
      | .stmts ss =>
        CharonStmtsSoundProp sc ctx ci TermPost Ω ss post it ∧
        CharonStmtsHdrProp sc ctx ci TermPost Ω ss post it
      | .stmt s =>
        if isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s then
          ∀ (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
            (rest : List MiniRust.LLBC.Statement)
            (st : AstState T ctx ci (s :: rest)) (laPost : LAstPost T GF)
            (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
            st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                      state := .Enabled, unwind_payloads := ci.up } →
            CharonStmtExits sc ctx ci TermPost rest post laPost Φ_s -∗
            CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Φ_s -∗
            LAstWP ctx ci TermPost ci.entryMask (s :: rest) laPost st
        else
          CharonSteppingStmtProp sc ctx ci TermPost Ω s post it
      | .intArms rem allBranches arms =>
        ∀ (k : Int) (it_k : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))),
          (k, it_k) ∈ arms →
          ∃ c brIdx blk,
            constExprMatchInt? c = some k ∧
            (c, brIdx) ∈ rem ∧
            allBranches[brIdx]? = some blk ∧
            CharonStmtsSoundProp sc ctx ci TermPost Ω blk.statements post it_k
      | .enumArms rem dataBranches fallback allBranches arms =>
        ∀ (d : Int) (it_fn : List (Σ τ : SymTy, sc.ctx.carrier τ) →
            SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))),
          (d, it_fn) ∈ arms →
          ∃ (br : ExpandEnumBranch) (blk : MiniRust.LLBC.Block),
            br ∈ rem ∧ br.disc = d ∧
            allBranches[switchTargetIdx dataBranches fallback (fun c =>
              match constExprMatchInt? c with | some n => n == br.disc | none => false)]? = some blk ∧
            ∀ (fieldVals : List (Σ τ : SymTy, sc.ctx.carrier τ))
              (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
              (Γ_br : SymValEnv sc.ctx)
              (st_br : AstState T ctx ci blk.statements) (laPost : LAstPost T GF)
              (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
              bindSymPairsTyped? sc.ctx br.fields fieldVals env_exec.vals = some Γ_br →
              st_br.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                           state := .Enabled, unwind_payloads := ci.up } →
              CharonStmtsExits sc ctx ci TermPost post laPost Φ_ex -∗
              CharonSimInvCtrl sc ci TermPost fr br.state (env_exec.withVals (fun _ => Γ_br)) -∗
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_fn fieldVals env_exec) Φ_ex -∗
              LAstWP ctx ci TermPost ci.entryMask blk.statements laPost st_br := by
  intro Ω tgt post it hsym
  induction hsym with
  | basicLeaf hbasic hsym_leaf =>
    simp only [basicStmt_not_zeroOrRet hbasic, Bool.false_eq_true, ↓reduceIte]
    intro fr rest st laPost Φ_s hth
    iintro Hupd
    iapply (hyps.basic_stmt_sound fr rest st laPost Φ_s hbasic hth hsym_leaf)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
    ihave Hk := ctrl_and4_1 $$ Hex
    iexists env_exec
    iframe Hsim Hwp Hk
  | storageLiveParam hle _hlive hpost =>
    rename_i Ω₀ loc _ _
    have hskip : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = true := by simp [hle]
    simp only [isZeroStepStmt, isReturnCharonStmt, hskip, Bool.or_false, ↓reduceIte]
    intro fr env_exec rest st laPost Φ_s hth
    iintro Hex Hsim Hwp
    ihave Hk := ctrl_and4_1 $$ Hex
    iapply last_fupd
    ihave Hwp' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env_exec) Φ_s $$ Hwp
    imod Hwp'
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim'⟩
    imodintro
    iapply (last_storageLive_skip (ctx := ctx) (ci := ci) hskip)
    iintro %st' %hst'
    have hsame : Thread.SameRuntime st.th st'.th := by
      rw [hst', hth]; exact Thread.SameRuntime_refl
    iapply Hk $$ %st.th %st' %hsame
    rw [hth]
    iexists Ω₀, fr, env_exec
    isplitr; · ipureintro; exact ⟨hpost, rfl, hfn_fr, hsort_fr⟩
    iframe Hsim' Hwp'
  | storageDeadParam hle hpost =>
    rename_i Ω₀ loc _
    have hskip : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = true := by simp [hle]
    simp only [isZeroStepStmt, isReturnCharonStmt, hskip, Bool.or_false, ↓reduceIte]
    intro fr env_exec rest st laPost Φ_s hth
    iintro Hex Hsim Hwp
    ihave Hk := ctrl_and4_1 $$ Hex
    iapply last_fupd
    ihave Hwp' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env_exec) Φ_s $$ Hwp
    imod Hwp'
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim'⟩
    imodintro
    iapply (last_storageDead_skip (ctx := ctx) (ci := ci) hskip)
    iintro %st' %hst'
    have hsame : Thread.SameRuntime st.th st'.th := by
      rw [hst', hth]; exact Thread.SameRuntime_refl
    iapply Hk $$ %st.th %st' %hsame
    rw [hth]
    iexists Ω₀, fr, env_exec
    isplitr; · ipureintro; exact ⟨hpost, rfl, hfn_fr, hsort_fr⟩
    iframe Hsim' Hwp'
  | dropLeaf hsym_leaf =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    intro fr rest st laPost Φ_s hth
    iintro Hupd
    iapply (hyps.drop_stmt_sound fr rest st laPost Φ_s hth hsym_leaf)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
    ihave Hk := ctrl_and4_1 $$ Hex
    iexists env_exec
    iframe Hsim Hwp Hk
  | callLeaf hsym_leaf =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    intro fr rest st laPost Φ_s hth
    iintro Hupd
    iapply (hyps.call_stmt_sound fr rest st laPost Φ_s hth hsym_leaf)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
    ihave Hk := ctrl_and4_1 $$ Hex
    iexists env_exec
    iframe Hsim Hwp Hk
  | shallowBoxDrop hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr
      hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
      hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty hdest_read
      hdest_noLB hw_dest _hrest ih_rest =>
    rename_i Ω₀ Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ tmpPl bPl destPl c uw rest_ss post_sh
      sp_b sp_dest tmpLoc it_b it_tmp it_dest h_b h_tmp h_dest innerTy v_tmp_old v_dest_old it_rest
    have hsh_core :
        ∀ (fr : StackFrame (BasicMem T))
          (st : AstState T ctx ci (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest_ss))
          (laPost : LAstPost T GF) (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
          st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                    state := .Enabled, unwind_payloads := ci.up } →
          ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            iprop(∃ env_exec : SymExecEnv sc.ctx,
              CharonStmtsExits sc ctx ci TermPost post_sh laPost Φ_ex ∗
              CharonSimInvCtrl sc ci TermPost fr Ω₀ env_exec ∗
              wpWith (sc.MSpecs ci.γt) ⊤ TermPost
                (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; let env₃ ← it_dest env₂; it_rest env₃) Φ_ex) ⊢@{IProp GF}
          LAstWP ctx ci TermPost ci.entryMask
            (.Assign tmpPl (.Ref bPl .Mut) :: .Call c destPl uw :: rest_ss) laPost st := by
      intro fr st laPost Φ_ex hth
      iintro Hupd
      iapply (hyps.shallowBoxDrop_sound fr st hth hdropCall hargs hb_expr hb_bounds hb_res hb_box
        hb_notInShr hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty
        htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
        hdest_ty hdest_read hdest_noLB hw_dest
        (fun env₃ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_rest env₃) Φ_ex))
      inext
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
      iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
      ihave Hwp_sp := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost
        (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) it_rest Φ_ex
        $$ Hwp %(by simp only [LawfulMonad.bind_assoc])
      iexists env_exec
      iframe Hsim Hwp_sp
      iintro %env₃ %fr' %st' %⟨_, hth'⟩ Hwp_rest Hsim3
      iapply (ih_rest.1 fr' env₃ st' laPost Φ_ex hth') $$ Hex Hsim3 Hwp_rest
    refine ⟨?_, ?_⟩
    · intro fr env_exec st laPost Φ_ex hth
      iintro Hex Hsim Hwp
      iapply (hsh_core fr st laPost Φ_ex hth)
      iapply ctrl_intro_later_lupd
      iexists env_exec; iframe Hex Hsim Hwp
    · intro _ fr st laPost Φ_ex hth
      iintro Hupd
      iapply LAstWP_to_LAstWPHdr
      iapply (hsh_core fr st laPost Φ_ex hth) $$ Hupd
  | nop hpost =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.true_or]
    intro fr env_exec rest st laPost Φ_s hth
    iintro Hex Hsim Hwp
    ihave Hk := ctrl_and4_1 $$ Hex
    iapply last_fupd
    ihave Hwp' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env_exec) Φ_s $$ Hwp
    imod Hwp'
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim'⟩
    imodintro
    iapply (last_nop (ctx := ctx) (ci := ci))
    iintro %st' %hst'
    have hsame : Thread.SameRuntime st.th st'.th := by
      rw [hst', hth]; exact Thread.SameRuntime_refl
    iapply Hk $$ %st.th %st' %hsame
    rw [hth]
    iexists _, fr, env_exec
    isplitr; · ipureintro; exact ⟨hpost, rfl, hfn_fr, hsort_fr⟩
    iframe Hsim' Hwp'
  | undefinedBehavior =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    intro fr rest st laPost Φ_s _
    iintro Hupd
    iapply last_later_lupd_false
    inext
    unfold LUpd1 LUpd
    iintro Hframe Hpool
    imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, _, Hsim, Hwp⟩
    icases charonSimInvCtrl_noUb $$ Hsim with ⟨%hNoUb, _⟩
    ihave HF := wpWith_ub_exfalso_ctrl (sc.MSpecs ci.γt) TermPost hNoUb _ Φ_s $$ Hwp
    imod HF with %hf
    exact False.elim hf
  | unsupported _ _ =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    intro fr rest st laPost Φ_s _
    iintro Hupd
    iapply last_later_lupd_false
    inext
    unfold LUpd1 LUpd
    iintro Hframe Hpool
    imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, _, Hsim, Hwp⟩
    icases charonSimInvCtrl_noUb $$ Hsim with ⟨%hNoUb, _⟩
    ihave HF := wpWith_ub_exfalso_ctrl (sc.MSpecs ci.γt) TermPost hNoUb _ Φ_s $$ Hwp
    imod HF with %hf
    exact False.elim hf
  | panicStmt =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    intro fr rest st laPost Φ_s hth
    iintro Hupd
    iapply (last_panic_lupd (fr := fr) (by rw [hth]; simp))
    inext
    unfold LUpd1 LUpd
    iintro Hframe Hpool
    imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, _, Hsim, Hwp⟩
    ihave Hwp' := ctrl_wpWith_panic_fupd (sc.MSpecs ci.γt) TermPost Φ_s $$ Hwp
    imod Hwp'
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%ret_p, %⟨hget0, _, _⟩, _⟩
    imodintro
    iframe Hframe' Hpool'
    iexists ret_p
    isplitr; · ipureintro; exact hget0
    iexact Hwp'
  | unwindResume =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    intro fr rest st laPost Φ_s hth
    iintro Hupd
    iapply (last_unwindResume_lupd (fr := fr) (by rw [hth]; simp))
    inext
    unfold LUpd1 LUpd
    iintro Hframe Hpool
    imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, _, Hsim, Hwp⟩
    ihave Hwp' := ctrl_wpWith_panic_fupd (sc.MSpecs ci.γt) TermPost Φ_s $$ Hwp
    imod Hwp'
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%ret_p, %⟨hget0, _, _⟩, _⟩
    imodintro
    iframe Hframe' Hpool'
    iexists ret_p
    isplitr; · ipureintro; exact hget0
    iexact Hwp'
  | unwindTerminate _ =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    intro fr rest st laPost Φ_s hth
    iintro Hupd
    iapply (last_unwindTerminate_lupd (fr := fr) (by rw [hth]; simp))
    inext
    unfold LUpd1 LUpd
    iintro Hframe Hpool
    imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, _, Hsim, Hwp⟩
    ihave Hwp' := ctrl_wpWith_panic_fupd (sc.MSpecs ci.γt) TermPost Φ_s $$ Hwp
    imod Hwp'
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%ret_p, %⟨hget0, _, _⟩, _⟩
    imodintro
    iframe Hframe' Hpool'
    iexists ret_p
    isplitr; · ipureintro; exact hget0
    iexact Hwp'
  | «assert» hcond hpost =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_assert_case sc ctx ci TermPost dropOracle callOracle hyps hcond hpost (fun _ => rfl)
  | «break» d hpost =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_break_case sc ctx ci TermPost dropOracle callOracle hyps d hpost
  | «continue» d hpost =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_continue_case sc ctx ci TermPost dropOracle callOracle hyps d hpost
  | «return» _ _ hpost =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_true]
    intro fr env_exec rest st laPost Φ_s hth
    iintro Hex Hsim Hwp
    ihave Hret := ctrl_and4_2 $$ Hex
    iapply last_fupd
    ihave Hwp' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.ret env_exec) Φ_s $$ Hwp
    imod Hwp'
    icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim'⟩
    imodintro
    iapply Hret $$ %fr %rest %st %env_exec %_ %laPost %⟨hpost, hth, hfn_fr, hsort_fr⟩ Hsim' Hwp'
  | nil hpost =>
    refine ⟨?_, ?_⟩
    · intro fr env_exec st laPost Φ_ex hth
      iintro Hex Hsim Hwp
      ihave Hn := ctrl_and4_1 $$ Hex
      iapply last_fupd
      ihave Hwp' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env_exec) Φ_ex $$ Hwp
      imod Hwp'
      icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim'⟩
      imodintro
      iapply (last_nil (ctx := ctx) (ci := ci))
      iapply Hn
      rw [hth]
      iexists _, fr, env_exec
      isplitr; · ipureintro; exact ⟨hpost, rfl, hfn_fr, hsort_fr⟩
      iframe Hsim' Hwp'
    · intro _ fr st laPost Φ_ex hth
      iintro Hupd
      iapply (last_nil_hdr (ctx := ctx) (ci := ci))
      inext
      unfold LUpd1 LUpd
      iintro Hframe Hpool
      imod Hupd $$ Hframe Hpool with ⟨Hframe', Hpool', %env_exec, Hex, Hsim, Hwp⟩
      ihave Hn := ctrl_and4_1 $$ Hex
      ihave Hwp' := ctrl_wpWith_pure_fupd (sc.MSpecs ci.γt) TermPost (.normal env_exec) Φ_ex $$ Hwp
      imod Hwp'
      icases hyps.symState_fr_ret0 fr _ env_exec $$ Hsim with ⟨%_, %⟨_, hfn_fr, hsort_fr⟩, Hsim'⟩
      imodintro
      iframe Hframe' Hpool'
      iapply Hn
      rw [hth]
      iexists _, fr, env_exec
      isplitr; · ipureintro; exact ⟨hpost, rfl, hfn_fr, hsort_fr⟩
      iframe Hsim' Hwp'
  | cons hs _hss ih_s ih_ss =>
    rename_i Ω₀ Ω₁ s ss post_c it_s it_ss
    let Φ_cons (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
        SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun
      | .normal env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ss env₁) Φ_ex
      | .brk d env₁ => Φ_ex (.brk d env₁)
      | .contLoop d env₁ => Φ_ex (.contLoop d env₁)
      | .ret env₁ => Φ_ex (.ret env₁)
    refine ⟨?_, ?_⟩
    · intro fr env_exec st laPost Φ_ex hth
      iintro Hex Hsim Hwp
      ihave Hwp_s0 := wpWith_cons_split (sc.MSpecs ci.γt) TermPost (it_s env_exec) it_ss Φ_ex
        $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
      ihave Hwp_s := wpWith_mono_pm (sc.MSpecs ci.γt) TermPost (it_s env_exec) _ (Φ_cons Φ_ex)
        (fun ex => by cases ex <;> (iintro H; iexact H)) $$ Hwp_s0
      ihave Hex_s := cons_stmtExits sc ctx ci TermPost ih_ss.1 laPost Φ_ex $$ Hex
      cases hz : isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ih_s
        iapply (ih_s fr ss st laPost (Φ_cons Φ_ex) hth)
        iapply ctrl_intro_later_lupd
        iexists env_exec; iframe Hex_s Hsim Hwp_s
      · simp only [hz, ↓reduceIte] at ih_s
        iapply (ih_s fr env_exec ss st laPost (Φ_cons Φ_ex) hth) $$ Hex_s Hsim Hwp_s
    · intro hnsr fr st laPost Φ_ex hth
      simp only [stmtsNoStepReturn, Bool.or_eq_false_iff] at hnsr
      rcases hnsr with ⟨hret_f, hand_f⟩
      cases hzero : isZeroStepStmt ctx.sb.argCount s
      · have hz_f : (isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s) = false := by
          simp [hzero, hret_f]
        simp only [hz_f, Bool.false_eq_true, ↓reduceIte] at ih_s
        iintro Hupd
        iapply LAstWP_to_LAstWPHdr
        iapply (ih_s fr ss st laPost (Φ_cons Φ_ex) hth)
        inext
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_s0 := wpWith_cons_split (sc.MSpecs ci.γt) TermPost (it_s env_exec) it_ss Φ_ex
          $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
        ihave Hwp_s := wpWith_mono_pm (sc.MSpecs ci.γt) TermPost (it_s env_exec) _ (Φ_cons Φ_ex)
          (fun ex => by cases ex <;> (iintro H; iexact H)) $$ Hwp_s0
        ihave Hex_s := cons_stmtExits sc ctx ci TermPost ih_ss.1 laPost Φ_ex $$ Hex
        iexists env_exec; iframe Hex_s Hsim Hwp_s
      · simp only [hzero, Bool.true_and] at hand_f
        iintro Hupd
        iapply (last_zeroStep_skip_hdr (ctx := ctx) (ci := ci) hzero)
        iintro %st' %hst'
        iapply (ih_ss.2 hand_f fr st' laPost Φ_ex (hst'.trans hth))
        inext
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_s0 := wpWith_cons_split (sc.MSpecs ci.γt) TermPost (it_s env_exec) it_ss Φ_ex
          $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
        ihave Hwp_s := wpWith_mono_pm (sc.MSpecs ci.γt) TermPost (it_s env_exec) _ (Φ_cons Φ_ex)
          (fun ex => by cases ex <;> (iintro H; iexact H)) $$ Hwp_s0
        ihave Hupd_z := zeroStep_stmt_lupd_aux sc ctx ci TermPost dropOracle callOracle hyps hs
          fr env_exec (Φ_cons Φ_ex) rfl hzero $$ Hsim Hwp_s
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hex] Hupd_z
        iintro ⟨%Ω_m, %env₁, %hpm, Hsim1, Hwp1⟩
        simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hpm
        subst hpm
        iexists env₁; iframe Hex Hsim1 Hwp1
  | consDiverge hs ih_s =>
    rename_i Ω₀ s ss post_d it_s
    refine ⟨?_, ?_⟩
    · intro fr env_exec st laPost Φ_ex hth
      iintro Hex Hsim Hwp
      ihave Hex_s := consDiverge_stmtExits sc ctx ci TermPost ss post_d laPost Φ_ex $$ Hex
      cases hz : isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ih_s
        iapply (ih_s fr ss st laPost Φ_ex hth)
        iapply ctrl_intro_later_lupd
        iexists env_exec; iframe Hex_s Hsim Hwp
      · simp only [hz, ↓reduceIte] at ih_s
        iapply (ih_s fr env_exec ss st laPost Φ_ex hth) $$ Hex_s Hsim Hwp
    · intro hnsr fr st laPost Φ_ex hth
      simp only [stmtsNoStepReturn, Bool.or_eq_false_iff] at hnsr
      rcases hnsr with ⟨hret_f, _⟩
      have hzero_f : isZeroStepStmt ctx.sb.argCount s = false := by
        cases hz : isZeroStepStmt ctx.sb.argCount s
        · rfl
        · exact False.elim (zeroStep_normal_ne_none_aux hs rfl hz rfl)
      have hz_f : (isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s) = false := by
        simp [hzero_f, hret_f]
      simp only [hz_f, Bool.false_eq_true, ↓reduceIte] at ih_s
      iintro Hupd
      iapply LAstWP_to_LAstWPHdr
      iapply (ih_s fr ss st laPost Φ_ex hth)
      inext
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
      iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
      ihave Hex_s := consDiverge_stmtExits sc ctx ci TermPost ss post_d laPost Φ_ex $$ Hex
      iexists env_exec; iframe Hex_s Hsim Hwp
  | reorgPre htgt hreorg _hrest ih =>
    rename_i Ω₀ Ω' tgt_r post_r xf it_r
    cases tgt_r with
    | stmts ss =>
      refine ⟨?_, ?_⟩
      · intro fr env_exec st laPost Φ_ex hth
        iintro Hex Hsim Hwp
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_ex $$ Hwp %rfl
        ihave Hupd := hyps.reorg_sound fr env_exec _ hreorg $$ Hsim Hwp_b
        iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iapply (ih.1 fr env₁ st laPost Φ_ex hth) $$ Hex Hsim1 Hwp1
      · intro hnsr fr st laPost Φ_ex hth
        iintro Hupd
        iapply (ih.2 hnsr fr st laPost Φ_ex hth)
        inext
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_ex $$ Hwp %rfl
        ihave Hupd_r := hyps.reorg_sound fr env_exec _ hreorg $$ Hsim Hwp_b
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hex] Hupd_r
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iexists env₁; iframe Hex Hsim1 Hwp1
    | stmt s =>
      cases hz : isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        intro fr rest st laPost Φ_s hth
        iintro Hupd
        iapply (ih fr rest st laPost Φ_s hth)
        inext
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_s $$ Hwp %rfl
        ihave Hupd_r := hyps.reorg_sound fr env_exec _ hreorg $$ Hsim Hwp_b
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hex] Hupd_r
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iexists env₁; iframe Hex Hsim1 Hwp1
      · simp only [hz, ↓reduceIte] at ih ⊢
        intro fr env_exec rest st laPost Φ_s hth
        iintro Hex Hsim Hwp
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_s $$ Hwp %rfl
        ihave Hupd := hyps.reorg_sound fr env_exec _ hreorg $$ Hsim Hwp_b
        iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iapply (ih fr env₁ rest st laPost Φ_s hth) $$ Hex Hsim1 Hwp1
    | intArms _ _ _ => cases htgt
    | enumArms _ _ _ _ _ => cases htgt
  | stateRelPre htgt hrel _hrest ih =>
    rename_i Ω₀ Ω' tgt_r post_r xf it_r
    cases tgt_r with
    | stmts ss =>
      refine ⟨?_, ?_⟩
      · intro fr env_exec st laPost Φ_ex hth
        iintro Hex Hsim Hwp
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_ex $$ Hwp %rfl
        ihave Hupd := hyps.stateRel_sound fr env_exec _ hrel $$ Hsim Hwp_b
        iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iapply (ih.1 fr env₁ st laPost Φ_ex hth) $$ Hex Hsim1 Hwp1
      · intro hnsr fr st laPost Φ_ex hth
        iintro Hupd
        iapply (ih.2 hnsr fr st laPost Φ_ex hth)
        inext
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_ex $$ Hwp %rfl
        ihave Hupd_r := hyps.stateRel_sound fr env_exec _ hrel $$ Hsim Hwp_b
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hex] Hupd_r
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iexists env₁; iframe Hex Hsim1 Hwp1
    | stmt s =>
      cases hz : isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        intro fr rest st laPost Φ_s hth
        iintro Hupd
        iapply (ih fr rest st laPost Φ_s hth)
        inext
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_s $$ Hwp %rfl
        ihave Hupd_r := hyps.stateRel_sound fr env_exec _ hrel $$ Hsim Hwp_b
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hex] Hupd_r
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iexists env₁; iframe Hex Hsim1 Hwp1
      · simp only [hz, ↓reduceIte] at ih ⊢
        intro fr env_exec rest st laPost Φ_s hth
        iintro Hex Hsim Hwp
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (xf env_exec) it_r Φ_s $$ Hwp %rfl
        ihave Hupd := hyps.stateRel_sound fr env_exec _ hrel $$ Hsim Hwp_b
        iapply (last_lupd (ctx := ctx) (ci := ci)) $$ Hupd
        iintro ⟨%env₁, Hwp1, Hsim1⟩
        iapply (ih fr env₁ rest st laPost Φ_s hth) $$ Hex Hsim1 Hwp1
    | intArms _ _ _ => cases htgt
    | enumArms _ _ _ _ _ => cases htgt
  | postWeaken htgt _hbody hweak ih =>
    rename_i Ω₀ tgt_w post₁ post₂ xf it_w
    cases tgt_w with
    | stmts ss =>
      refine ⟨?_, ?_⟩
      · intro fr env_exec st laPost Φ_ex hth
        iintro Hex Hsim Hwp
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_w env_exec)
          (symWeakenCont xf) Φ_ex $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
        ihave Hex' := charonStmtsExits_weaken sc ctx ci TermPost hyps.stateRel_sound hweak laPost Φ_ex $$ Hex
        iapply last_lupd_post
        iapply (ih.1 fr env_exec st (laPost.lupd ctx ci ci.entryMask) _ hth) $$ Hex' Hsim Hwp_b
      · intro hnsr fr st laPost Φ_ex hth
        iintro Hupd
        iapply last_lupd_post_hdr
        iapply (ih.2 hnsr fr st (laPost.lupd ctx ci ci.entryMask) _ hth)
        inext
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_w env_exec)
          (symWeakenCont xf) Φ_ex $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
        ihave Hex' := charonStmtsExits_weaken sc ctx ci TermPost hyps.stateRel_sound hweak laPost Φ_ex $$ Hex
        iexists env_exec; iframe Hex' Hsim Hwp_b
    | stmt s =>
      cases hz : isZeroStepStmt ctx.sb.argCount s || isReturnCharonStmt s
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        intro fr rest st laPost Φ_s hth
        iintro Hupd
        iapply last_lupd_post
        iapply (ih fr rest st (laPost.lupd ctx ci ci.entryMask) _ hth)
        inext
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
        iintro ⟨%env_exec, Hex, Hsim, Hwp⟩
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_w env_exec)
          (symWeakenCont xf) Φ_s $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
        ihave Hex' := charonStmtExits_weaken sc ctx ci TermPost hyps.stateRel_sound rest hweak laPost Φ_s $$ Hex
        iexists env_exec; iframe Hex' Hsim Hwp_b
      · simp only [hz, ↓reduceIte] at ih ⊢
        intro fr env_exec rest st laPost Φ_s hth
        iintro Hex Hsim Hwp
        ihave Hwp_b := wpWith_bind_inv_pm (sc.MSpecs ci.γt) TermPost (it_w env_exec)
          (symWeakenCont xf) Φ_s $$ Hwp %(by (try dsimp only); congr 1; funext ex; cases ex <;> rfl)
        ihave Hex' := charonStmtExits_weaken sc ctx ci TermPost hyps.stateRel_sound rest hweak laPost Φ_s $$ Hex
        iapply last_lupd_post
        iapply (ih fr env_exec rest st (laPost.lupd ctx ci ci.entryMask) _ hth) $$ Hex' Hsim Hwp_b
    | intArms _ _ _ => cases htgt
    | enumArms _ _ _ _ _ => cases htgt
  | switchConcreteBool hscrut hbool hget _hbr ih_br =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_switchConcreteBool_case sc ctx ci TermPost dropOracle callOracle hyps
      hswitch_bool_ty hswitch_bool_tgt hscrut hbool hget ih_br.1 (fun _ => rfl)
  | switchSymBool hscrut hgetT hgetF _hbrT _hbrF ihT ihF =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_switchSymBool_case sc ctx ci TermPost dropOracle callOracle hyps
      hswitch_bool_ty hswitch_bool_tgt hscrut hgetT hgetF ihT.1 ihF.1 (fun _ => rfl)
  | intArmsNil =>
    intro k it_k hmem; cases hmem
  | intArmsCons hk hblk _hbr _hrest ih_br ih_rest =>
    intro k' it_k' hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with hk_eq hit_eq; subst hk_eq; subst hit_eq
      exact ⟨_, _, _, hk, .head _, hblk, ih_br.1⟩
    · obtain ⟨c', brIdx', blk', hk', hmem', hblk', ih'⟩ := ih_rest k' it_k' htail
      exact ⟨c', brIdx', blk', hk', .tail _ hmem', hblk', ih'⟩
  | switchInt hscrut harms hget_d _hdef ih_arms ih_def =>
    rename_i _ _ _ _ _ ity _ it_s it_arms _ it_def _
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_switchInt_case sc ctx ci TermPost dropOracle callOracle hyps
      hswitch_int_tgt hswitch_int_nodup hscrut harms hget_d ih_arms ih_def.1
      (fun env_exec => by
        congr 1; funext ⟨env₁, a_i⟩
        rcases _h1 : carrierToScalarVal? sc.ctx (.Integer ity) a_i with _ | sv <;> simp only
        rcases _h2 : sv.intVal? with _ | n <;> simp only
        rcases h3 : it_arms.find? (fun p => p.1 == n) with _ | ⟨_, _⟩ <;> simp only [h3])
  | switchEnumConcrete hcopy hexpr hbounds hres hread hget _hbr ih_br =>
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_switchEnumConcrete_case sc ctx ci TermPost dropOracle callOracle hyps
      hswitch_int_tgt hswitch_enum_ty hswitch_enum_m hcopy hexpr hbounds hres hread hget ih_br.1
      (fun _ => rfl)
  | enumArmsNil =>
    intro d it_fn hmem; cases hmem
  | enumArmsCons hblk _hbr _hrest ih_br ih_rest =>
    intro d it_fn hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with hd_eq hfn_eq; subst hd_eq; subst hfn_eq
      refine ⟨_, _, .head _, rfl, hblk, ?_⟩
      intro fieldVals fr env_exec Γ_br st_br laPost Φ_ex hbind hth_br
      iintro Hex Hsim_br Hwp_br
      irevert Hwp_br; dsimp only; rw [hbind]; iintro Hwp_br
      iapply (ih_br.1 fr (env_exec.withVals (fun _ => Γ_br)) st_br laPost Φ_ex hth_br)
        $$ Hex Hsim_br Hwp_br
    · obtain ⟨br', blk', hmem', hdisc', hblk', ih'⟩ := ih_rest d it_fn htail
      exact ⟨br', blk', .tail _ hmem', hdisc', hblk', ih'⟩
  | switchEnumSym hcopy hexpr hbounds hres hread hexp _harms ih_arms =>
    rename_i _ Ω₁ _ _ _ _ it_pl h_scrut tyId σ rs ts cs trs enumBranches it_arms _ _
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_switchEnumSym_case sc ctx ci TermPost dropOracle callOracle hyps
      hswitch_int_tgt hswitch_enum_ty hswitch_enum_m hcopy hexpr hbounds hres hread hexp ih_arms
      (fun env_exec => by
        congr 1; funext env₁
        rcases _h1 : env₁.vals σ (.adt tyId rs ts cs trs) with _ | a_enum <;> simp only
        rcases _h2 : sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum with
          _ | ⟨_vid, d, ⟨fieldTys, tup⟩⟩ <;> simp only
        rcases h3 : it_arms.find? (fun p => p.1 == d) with _ | ⟨_, _⟩ <;> simp only [h3])
  | loop hinit hbody ih_body =>
    rename_i _ _ _ _ xf_init it_body
    dsimp only [isZeroStepStmt, isReturnCharonStmt, Bool.or_self]
    exact symEval_loop_case sc ctx ci TermPost dropOracle callOracle hyps
      hbrk_reach hinit hbody ih_body
      (fun env_exec => by
        congr 1; funext env_inv
        congr 1; funext env_cur; dsimp only [symLoopStep]
        congr 1; funext ex
        cases ex with
        | normal _ | ret _ => rfl
        | brk d _ | contLoop d _ => cases d <;> rfl)

/-- Top-level `SymEvalStmtsCharon` soundness specialization (`M60` → `M63`/`M65`/`M66`),
    directly discharging `LAstWP ... LAstPost.empty st` via `hret_cont` (`last_return_general`)
    with zero external `hloop_later` hypothesis. -/
theorem symEvalStmts_sound
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_bool_ty : ∀ data : SwitchData,
      (∃ Ω Ω₁ it_s v_s, EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s) →
      operandTy data.scrutinee = .Scalar .Bool)
    (hswitch_bool_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (b : Bool) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => (n != 0) == b | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data (if b then 1 else 0)]? = some blk)
    (hswitch_int_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (iv : Int) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == iv | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data iv]? = some blk)
    (hswitch_int_nodup : ∀ (data : SwitchData) (c : ConstExpr) (brIdx : Nat) (k : Int) (blk : MiniRust.LLBC.Block)
        (branches : List MiniRust.LLBC.Block),
      (c, brIdx) ∈ data.branches → constExprMatchInt? c = some k → branches[brIdx]? = some blk →
      branches[switchTargetIdx data.branches data.fallback (fun c' =>
        match constExprMatchInt? c' with | some n => n == k | none => false)]? = some blk)
    (hswitch_enum_ty : ∀ (data : SwitchData) (pl : MiniRust.LLBC.Place),
      data.scrutinee = .Copy pl → isEnumPlaceTy ctx.krate pl.ty = true)
    (hswitch_enum_m : ∀ (p : MiniRust.LLBC.Place) ptId mPt,
      TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = .Enum variants dt d sz al)
    (hbrk_reach : ∀ {body : MiniRust.LLBC.Block} {Ω_inv : SymState} {post : SymPost}
        {it_body : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))},
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body →
      stmtsReachableBreakDepth 0 body.statements = true ∨
        (post.enterLoop Ω_inv).get (.brk 0) = none)
    {Ω Ω_end : SymState} {ss : List MiniRust.LLBC.Statement}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hsym : SymEvalCanonical krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle
      ctx.sb.argCount Ω (.stmts ss) (SymPost.ofRet Ω_end) it)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (st : AstState T ctx ci ss)
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up }) :
    CharonSimInvCtrl sc ci TermPost fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Φ_ex -∗
    (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
       (st_ret : AstState T ctx ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
       (laPost_r : LAstPost T GF),
      ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
        fr_end.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
      CharonSimInvCtrl sc ci TermPost fr_end Ω_end env_end -∗
      Φ_ex (.ret env_end) -∗
      LAstWP ctx ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret) -∗
    LAstWP ctx ci TermPost ci.entryMask ss LAstPost.empty st := by
  iintro Hsim Hwp Hret
  have hmain := (symEval_sound sc ctx ci TermPost dropOracle callOracle hyps
    hswitch_bool_ty hswitch_bool_tgt hswitch_int_tgt hswitch_int_nodup hswitch_enum_ty
    hswitch_enum_m hbrk_reach hsym).1
  iapply (hmain fr env_exec st LAstPost.empty Φ_ex hth) $$ [Hret] Hsim Hwp
  isplit
  · iintro %_ ⟨%_, %_, %_, %⟨hp, _⟩, _⟩; simp [SymPost.get, SymPost.ofRet] at hp
  isplit
  · iintro %fr_r %deadRest %st_ret %env_r %Ω_r %laPost_r %⟨hp_r, hth_r, hfn_r, hsort_r⟩ Hsim_r Hφ_r
    simp [SymPost.get, SymPost.ofRet] at hp_r
    subst hp_r
    iapply Hret $$ %fr_r %deadRest %st_ret %env_r %laPost_r %⟨hth_r, hfn_r, hsort_r⟩ Hsim_r Hφ_r
  isplit
  · iintro %_ %_ ⟨%_, %_, %_, %⟨hp, _⟩, _⟩; simp [SymPost.get, SymPost.ofRet] at hp
  · iintro %_ %_ ⟨%_, %_, %_, %⟨hp, _⟩, _⟩; simp [SymPost.get, SymPost.ofRet] at hp

/-- Direct 4-conjunct entry bridge for `symEvalStmts_sound` consuming `StmtSoundBasic`'s
    4-conjunct simulation invariant (`⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝ ∗ CharonStateInterp ∗ NaPool ∗ pinInv`)
    and threading `pinInv` cleanly to the `.Return` continuation. -/
theorem symEvalStmts_sound_4conj
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (pinInv : IProp GF)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    (hyps : ControlLeafHyps sc ctx ci TermPost dropOracle callOracle)
    (hswitch_bool_ty : ∀ data : SwitchData,
      (∃ Ω Ω₁ it_s v_s, EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω data.scrutinee v_s (.scalar .Bool) Ω₁ it_s) →
      operandTy data.scrutinee = .Scalar .Bool)
    (hswitch_bool_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (b : Bool) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => (n != 0) == b | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data (if b then 1 else 0)]? = some blk)
    (hswitch_int_tgt : ∀ (data : SwitchData) (branches : List MiniRust.LLBC.Block) (iv : Int) (blk : MiniRust.LLBC.Block),
      branches[switchTargetIdx data.branches data.fallback (fun c =>
        match constExprMatchInt? c with | some n => n == iv | none => false)]? = some blk →
      branches[astSwitchTarget ctx.krate data iv]? = some blk)
    (hswitch_int_nodup : ∀ (data : SwitchData) (c : ConstExpr) (brIdx : Nat) (k : Int) (blk : MiniRust.LLBC.Block)
        (branches : List MiniRust.LLBC.Block),
      (c, brIdx) ∈ data.branches → constExprMatchInt? c = some k → branches[brIdx]? = some blk →
      branches[switchTargetIdx data.branches data.fallback (fun c' =>
        match constExprMatchInt? c' with | some n => n == k | none => false)]? = some blk)
    (hswitch_enum_ty : ∀ (data : SwitchData) (pl : MiniRust.LLBC.Place),
      data.scrutinee = .Copy pl → isEnumPlaceTy ctx.krate pl.ty = true)
    (hswitch_enum_m : ∀ (p : MiniRust.LLBC.Place) ptId mPt,
      TyLowers ctx.krate ctx.ptrSize pc.bundle p.ty ptId →
      MiniRust.Poly.resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId = .ok mPt →
      ∃ variants dt d sz al, mPt = .Enum variants dt d sz al)
    (hbrk_reach : ∀ {body : MiniRust.LLBC.Block} {Ω_inv : SymState} {post : SymPost}
        {it_body : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))},
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle ctx.sb.argCount
        Ω_inv (.stmts body.statements) (post.enterLoop Ω_inv) it_body →
      stmtsReachableBreakDepth 0 body.statements = true ∨
        (post.enterLoop Ω_inv).get (.brk 0) = none)
    {Ω Ω_end : SymState} {ss : List MiniRust.LLBC.Statement}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (hsym : SymEvalCanonical krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle
      ctx.sb.argCount Ω (.stmts ss) (SymPost.ofRet Ω_end) it)
    (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
    (st : AstState T ctx ci ss)
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up }) :
    (⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗
      NaPool ci.γt (↑unsyncN) ∗
      pinInv) -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Φ_ex -∗
    (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
       (st_ret : AstState T ctx ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
       (laPost_r : LAstPost T GF),
      ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
        fr_end.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
      (⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
        CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end ∗
        NaPool ci.γt (↑unsyncN) ∗
        pinInv) -∗
      Φ_ex (.ret env_end) -∗
      LAstWP ctx ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret) -∗
    LAstWP ctx ci TermPost ci.entryMask ss LAstPost.empty st := by
  iintro H4 Hwp Hret
  icases (charonSimInvCtrl_bridge_4conj sc ci TermPost pinInv fr Ω env_exec).mp $$ H4
    with ⟨Hsim, Hpin⟩
  iapply (symEvalStmts_sound sc ctx ci TermPost dropOracle callOracle hyps
    hswitch_bool_ty hswitch_bool_tgt hswitch_int_tgt hswitch_int_nodup hswitch_enum_ty
    hswitch_enum_m hbrk_reach hsym fr env_exec st Φ_ex hth)
    $$ Hsim Hwp [Hret Hpin]
  iintro %fr_end %deadRest %st_ret %env_end %laPost_r %hp Hsim_end Hφ
  iapply Hret $$ %fr_end %deadRest %st_ret %env_end %laPost_r %hp [Hsim_end Hpin] Hφ
  iapply (charonSimInvCtrl_bridge_4conj sc ci TermPost pinInv fr_end Ω_end env_end).mpr
  iframe Hsim_end Hpin

end SymEvalMainSound

end Aeneas.IrisWP
