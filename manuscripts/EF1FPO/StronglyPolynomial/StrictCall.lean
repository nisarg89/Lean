import EF1FPO.StronglyPolynomial.SolverAllocation
import EF1FPO.StronglyPolynomial.AcceptedProducts
import EF1FPO.StronglyPolynomial.SolverLaunch
import EF1FPO.StronglyPolynomial.TrialPreparation
import EF1FPO.StronglyPolynomial.TrialPacking
import EF1FPO.StronglyPolynomial.ReplayRewire
import EF1FPO.StronglyPolynomial.TrialReplay
import EF1FPO.StronglyPolynomial.StrictTrialRows
import EF1FPO.StronglyPolynomial.BracketSpill
import EF1FPO.StronglyPolynomial.FactorLoader
import EF1FPO.StronglyPolynomial.DecisionReadout
import EF1FPO.StronglyPolynomial.ExactController
import EF1FPO.StronglyPolynomial.StrictSearchDialogue

/-! One ordinary strict call with a fixed runtime solver. The retained input
tables are the actual prepared forest tables at entry. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictCall

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open EF1FPO.NativePrimitiveNames (strictCount strictIndex strictNames)
open V5DecisionSystem (Primitive decisionSystem)
open V5ParametricBracketRAM (Slot Report)
open V5RamSize (Height)
abbrev Mem := Memory ℚ

def bracket := BracketSpill.bracket
def selectAgent : Fragment := .ofBlock (.op (.addrCopy 550 246))

def initializeRecorder : Fragment := .ofBlock (.straight
  [.addrConst 686 0,.addrConst 688 0,.const 14 0,.store 690 14])

def entry (C e : ℕ) : Fragment := .seq selectAgent <|
  .seq (SolverAllocation.fragment false C e) <| .seq (.ofBlock BracketSpill.save) <|
  .seq FactorLoader.strict <| .seq SolverLaunch.fragment initializeRecorder

def shortTrial (p : BitProgram) (A d : ℕ) : Fragment :=
  V5NativeShortQuery.fragment p V5ReplayPairRAM.TrialReplay.bases 260
    V5ReplayPairRAM.TrialReplay.service (TrialPreparation.fragment A d)
    StrictTrialRows.fragment (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment)
    TrialPacking.fragment

noncomputable def fragment (C e : ℕ) : Fragment := .seq (entry C e) <|
  .seq (V5NativeExactReadout.fragment (shortTrial ExactController.program ExactController.coefficient ExactController.degree)
    V5ReplayPairRAM.TrialReplay.Layout.outputPorts) <|
  .seq (DecisionReadout.fragment 668) (.ofBlock BracketSpill.restore)

def factors {J : Instance} (d : V5DecisionAlgorithm.Input J) : Fin (strictCount J) → ℚ :=
  fun a => V5DecisionAlgorithm.factors d ((strictNames J).decode a)

def accepts {J : Instance} (d : V5DecisionAlgorithm.Input J) (i : J.Agent)
    (p : V5Exact.Paths J.n (strictCount J)) : Bool :=
  decide (factors d (strictIndex .floor) ≤ (((p i).map (factors d)).prod)^2)

noncomputable def rootHeight : Polynomial ℕ := Polynomial.C 4 * Polynomial.X^2

theorem rootHeight_bound (x m vBits u v : ℕ) (goods : m≤x) (rho : u≤vBits) (valuation : v≤vBits) :
    u+(v*(m+1)+m) ≤ rootHeight.eval (x+vBits+1) := by
  let Z := x+vBits+1
  have hz : 1 ≤ Z := by dsimp [Z]; omega
  have hx : x ≤ Z := by dsimp [Z]; omega
  have hv : vBits ≤ Z := by dsimp [Z]; omega
  have hm : m+1 ≤ Z := by dsimp [Z]; omega
  have mul := Nat.mul_le_mul (valuation.trans hv) hm
  have ge : Z ≤ Z*Z := by simpa using Nat.mul_le_mul_left Z hz
  change _ ≤ rootHeight.eval Z
  rw [show rootHeight.eval Z = 4*(Z*Z) by simp [rootHeight,pow_two]]
  omega

structure Reachable (J : Instance) (d : V5DecisionAlgorithm.Input J) (i : J.Agent)
    (N M cap : ℕ) (s : Mem) : Prop where
  publicRows : s.index 41=N
  publicGoods : s.index 42=M
  rows : s.index 8=J.n
  goods : s.index 6=J.m
  agent : s.index 246=i.val
  dimensions : J.n=N ∧ J.m≤N+M
  lowCap : RuntimeWorkspace.limitCap (strictCount J) J.n ≤ cap
  valuationsHigh : cap < s.index 11
  ratiosHigh : cap < s.index 13
  phiHigh : cap < s.index 46+J.n
  valueRoom : s.index 11+J.n*J.m ≤ s.index 45
  rhoRoom : s.index 13+J.n ≤ s.index 45
  centersHigh : 64 ≤ s.index 45
  centersRoom : s.index 45+J.n ≤ s.index 46
  val : ∀ (j : J.Agent) (g : J.Good), s.data (s.index 11+j.val*J.m+g.val)=J.v j g
  rho : ∀ j : J.Agent, s.data (s.index 13+j.val)=d.rho j
  phi : s.data 6=d.phi
  phiBackup : s.data (s.index 46+J.n)=d.phi

def scratch (J : Instance) (m : Mem) (cap : ℕ) : V5ParametricBracketRAM.Scratch :=
  let F := RuntimeWorkspace.factorBase (m.index 46) J.n
  ⟨fun j => (j≤cap ∧ ¬V5ParametricBracketRAM.localData bracket j) ∨ j≥F,
   fun j => ¬(j=244 ∨ j=246 ∨ (450≤j ∧ j≤484 ∧ j%2=0) ∨
     V5ParametricBracketRAM.localIndex bracket j)⟩

noncomputable def world {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (hd : d.Matches f) (i : J.Agent) :=
  V5StrictRecorder.Dialogue.Search.Strict.center hd (factors d)
    (V5TightPathsRAM.Reader.roster J.n (strictCount J)) (accepts d i) ExactController.program

structure Result {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (slot : Option ℕ)
    (B H cap : ℕ) (s t : Mem) (verdict : Bool) (hist : List (ℚ × Bool)) : Prop where
  exact : verdict=true ↔ V5Localize.Decision f i (q : ℝ)
  report : Report bracket ⟨verdict,V5StrictRecorder.rootAt (hist.map Prod.fst) slot⟩ t
  theory : ∃ calls ≤ V5EllipsoidNativeSearch.horizon (strictCount J) (2*J.n+2),
    V5StrictRecorder.Dialogue.Search.Run ExactController.program (world matched i)
      (V5StrictRecorder.Dialogue.probe q) B verdict 0 (1,0) calls hist
  roots : ∀ a yes, (a,yes) ∈ hist → 0<a ∧ Height H a
  frame : V5ParametricBracketRAM.Frame (V5ParametricBracketRAM.oracleData bracket (scratch J s cap))
    (V5ParametricBracketRAM.oracleIndex bracket (scratch J s cap)) s t

instance (C e : ℕ) : (entry C e).FixedAccess := by
  unfold entry selectAgent initializeRecorder
  infer_instance

instance (p : BitProgram) (A d : ℕ) : (shortTrial p A d).FixedAccess := by
  letI : StrictTrialRows.cellFragment.FixedAccess := by
    unfold StrictTrialRows.cellFragment CaptureNormalize.fragment CaptureNormalize.block
    unfold StrictCell.fragment StrictStage.fragment StrictStage.final DenseRowSetup.fragment
    infer_instance
  letI : StrictTrialRows.fragment.FixedAccess := by unfold StrictTrialRows.fragment; infer_instance
  letI : (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment).FixedAccess := by
    unfold V5TightPathsRAM.TrialExtraction.fragment V5TightPathsRAM.TrialExtraction.endFragment
    infer_instance
  letI : TrialPacking.fragment.FixedAccess := by
    unfold TrialPacking.fragment TrialPacking.tagged ShortPacking.wipe
    infer_instance
  unfold shortTrial
  infer_instance

theorem fixedAccess (C e : ℕ) : (fragment C e).FixedAccess := by
  letI : (V5NativeExactReadout.fragment
      (shortTrial ExactController.program ExactController.coefficient ExactController.degree)
      V5ReplayPairRAM.TrialReplay.Layout.outputPorts).FixedAccess := V5NativeExactReadout.fixedAccess _ _
  unfold fragment DecisionReadout.fragment DecisionReadout.block BracketSpill.restore BracketSpill.copySpan
  infer_instance

end EF1FPO.StronglyPolynomial.StrictCall
