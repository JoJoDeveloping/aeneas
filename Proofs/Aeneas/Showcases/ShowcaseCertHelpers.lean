/-
  Wave-5B Shared Crate Lowering, Monomorphization Certificate Helpers, & 1-Call Adequacy Wrapper
  (`Aeneas.Showcases.ShowcaseCertHelpers`, companion to `M80..M83` `*Defs.lean` & `*Main.lean`).

  Re-exports the pure (`0`-`IrisWP`) certificate core from `ShowcaseCertHelpersCore` and adds
  the 1-call whole-crate operational adequacy wrapper `linked_charon_crate_adequacy_x86_64`
  combining `CrateLoweringAndMonoCerts X86_64`, `LinkedCharonCrate`, and
  `aeneas_imported_crate_adequacy_x86_64`.
-/
import Proofs.Aeneas.Showcases.ShowcaseCertHelpersCore
import Proofs.Aeneas.LinkedCrate
import Proofs.Aeneas.AeneasAdequacy

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (FunDeclId)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree
open _root_.Aeneas.IrisWP

/-- Lift a pure `CrateLoweringAndMonoCertsCore` (`ShowcaseCertHelpersCore`) into
    `Aeneas.IrisWP.CrateLoweringAndMonoCerts`. -/
def CrateLoweringAndMonoCertsCore.toCrateLoweringAndMonoCerts {T : Type} [Target T]
    {krate : MiniRust.LLBC.Reg.Crate} {bundle : PolyBundle} {prog : MiniRust.Program}
    {safeFunIds : List FunDeclId}
    (c : CrateLoweringAndMonoCertsCore T krate bundle prog safeFunIds) :
    CrateLoweringAndMonoCerts T krate bundle prog safeFunIds where
  oracleValid := c.oracleValid
  polyTysWf := c.polyTysWf
  oracleExact := c.oracleExact
  noCycleStubs := c.noCycleStubs
  tbl := c.tbl
  mainFunId := c.mainFunId
  mainName := c.mainName
  mainFn := c.mainFn
  monoInst? := c.monoInst?.map (·.down)
  hEntry := c.hEntry
  hMainKey := c.hMainKey
  hStartWrap := c.hStartWrap
  hMainFn := c.hMainFn
  mainAbiOk := c.mainAbiOk
  safeFunLowered := c.safeFunLowered

/-! ## Section 5: 1-Call `LinkedCharonCrate` Operational Adequacy Wrapper (`M78 + M79 → M80..M83`) -/

section LinkedCrateAdequacyWrapper

/-- **1-Call Whole-Crate Operational Adequacy (`linked_charon_crate_adequacy_x86_64`)**:
    Connects a crate's `CrateLoweringAndMonoCerts X86_64` (`*Defs.lean`), its `LinkedCharonCrate`
    instance (`LinkedCrate.lean`), and `wpWith` on `main_itree ()` directly to the closed
    `AeneasGF` `X86_64` operational adequacy guarantee (`aeneas_imported_crate_adequacy_x86_64`). -/
theorem linked_charon_crate_adequacy_x86_64
    {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate)
    (bundle : PolyBundle) (prog : MiniRust.Program)
    (safeFunIds : List MiniRust.LLBC.FunDeclId)
    (certs : CrateLoweringAndMonoCerts X86_64 krate bundle prog safeFunIds)
    (hInit : prog.InitOk X86_64 = true)
    (hwide : Target.WidePtrWf X86_64)
    (allowAbort : Bool) (ExpectedIO : String → String → Prop)
    (main_itree : Unit → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (Hlink : ∀ [InvGS AeneasGF] [BasicMemGS X86_64 AeneasGF] [OutputGS AeneasGF]
        [ThreadStatusGS AeneasGF] [ParLockGS AeneasGF]
        (γt : LLBCThreadId) (pc : ProgCtx X86_64),
      pc.bundle = bundle → pc.env.prog = prog →
      pc.env.stdout = .Stdout → pc.env.stderr = .Stderr →
      ⊢ NaPool γt (↑unsyncN) -∗
        GlobalAndFnInitResources X86_64 pc.env prog -∗
        thread_count 1 -∗ par_lock_count 0 -∗
        output_is .Stdout "" -∗ output_is .Stderr "" -∗
        |={⊤}=> ∃ (MSpecs : LLBCThreadId → MagicSpecs AeneasGF Eff)
            (sglob : StaticGlobalEnv X86_64 AeneasGF Eff pc)
            (lc : LinkedCharonCrate X86_64 AeneasGF Eff pc sglob certs.tbl
              (aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO)
              MSpecs krate safeFunIds),
          ⌜lc.mainEntry.funId = certs.mainFunId ∧ lc.main_itree = main_itree⌝ ∗
          sglob.inv ∗
          NaPool γt (↑unsyncN) ∗
          wpWith (MSpecs γt) ⊤ (aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO)
            (main_itree ())
            (fun () => iprop(aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MachineStop ∧
              aeneasTermPost (GF := AeneasGF) allowAbort ExpectedIO .MemoryLeak))) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) prog () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out err) ∨
            info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
          (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              (((info = .MachineStop ∨ info = .MemoryLeak) ∧ ExpectedIO out' err') ∨
                info = .Deadlock ∨ (allowAbort = true ∧ info = .Abort)) ∧
              (∀ msg, info ≠ .Ub msg) ∧ (allowAbort = false → info ≠ .Abort) ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine aeneas_imported_crate_adequacy_x86_64 prog hInit hwide certs.mainName certs.mainFn
    certs.hStartWrap certs.hMainFn certs.mainAbiOk bundle certs.oracleValid certs.polyTysWf
    certs.oracleExact certs.noCycleStubs allowAbort ExpectedIO main_itree ?_
  intro _ _ _ _ _ γt pc hpc_bundle hpc_prog hpc_out hpc_err
  iintro Hpool Hinit Hth Hpar Hout Herr
  ihave Hlnk := Hlink γt pc hpc_bundle hpc_prog hpc_out hpc_err
    $$ Hpool Hinit Hth Hpar Hout Herr
  imod Hlnk with ⟨%MSpecs, %sglob, %lc, %hmain_eq, Hsglob, Hpool, Hwp⟩
  rcases hmain_eq with ⟨hmain_id, hmain_tree⟩
  have hkey :
      certs.tbl.fnOfKey
        { funId := lc.mainEntry.funId, env := lc.hmain_valid.hvalid.hκ.monoEnv } =
      some certs.mainName := by
    rw [hmain_id, lc.hmain_valid.hmono_emp]
    exact certs.hMainKey
  have hfn : pc.env.prog.functions.get certs.mainName = some certs.mainFn := by
    rw [hpc_prog]
    exact certs.hMainFn
  rw [← hmain_tree]
  ihave ⟨Hspec, Hpre, Hpost⟩ := lc.main_pre_and_spec hkey hfn γt $$ [Hsglob Hpool Hwp]
  · isplitl [Hsglob]; · iexact Hsglob
    isplitl [Hpool]; · iexact Hpool
    iexact Hwp
  imodintro
  iexists MSpecs, _
  isplitl [Hspec]; · iexact Hspec
  isplitl [Hpre]; · iexact Hpre
  iexact Hpost

end LinkedCrateAdequacyWrapper

end Aeneas.Showcases
