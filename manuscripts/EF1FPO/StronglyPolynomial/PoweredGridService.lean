import EF1FPO.StronglyPolynomial.GridTrialPacket
import EF1FPO.StronglyPolynomial.GridReadout
import EF1FPO.StronglyPolynomial.ReplayPlacement
import EF1FPO.StronglyPolynomial.SolverAllocation
import EF1FPO.StronglyPolynomial.SolverReadout
import EF1FPO.StronglyPolynomial.TrialExtraction
import EF1FPO.StronglyPolynomial.EndpointPass
import EF1FPO.StronglyPolynomial.ForestPlacement
import EF1FPO.StronglyPolynomial.PoweredBidsFrame

/-! The powered-grid service executes the actual common allocator, factor
loader, numerical launch, short controller, path extraction, ordered replay,
packing, exact product and final copy. The ceiling-call wrapper saves the
retained forest indices and restores them before staging the deletion scan. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.PoweredGridService

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Call OracleSpec
open V5NativeSearchSetup (Mem Safe)
open V5ReplayPairRAM.TrialReplay (bases service)
open V5CeilingPassRAM (staysIndex)
open RuntimeWorkspace (dimension limitCap factorBase)

def trial (p : BitProgram) (A d : ℕ) : Fragment :=
  V5NativeShortQuery.fragment p bases 260 service (TrialPreparation.fragment A d)
    GridTrialRows.fragment (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment) TrialPacking.fragment

def raw (p : BitProgram) (A d C e : ℕ) : Fragment :=
  (SolverAllocation.fragment true C e).seq <| GridFactors.fragment.seq <|
    SolverLaunch.fragment.seq <| (SolverReadout.fragment (trial p A d)).seq GridReadout.fragment

def setPorts : List Boot.AddressOp := [.copy 564 45,.copy 566 46]

def scanPlan : HeaderPlan 768 :=
  [(32,.reg 46),(30,.reg 46 + .reg 8 + 1),(33,.reg 30 + .reg 28),(31,.reg 33 + .reg 6)]

def fragment (p : BitProgram) (A d C e : ℕ) : Fragment :=
  (Fragment.ofBlock EndpointPass.backupHeader).seq <|
    (Fragment.ofBlock (Boot.program setPorts)).seq <|
      (StrictCallFrame.fragment (raw p A d C e)).seq (Fragment.ofBlock (HeaderPlan.code 768 scanPlan))

instance trial_fixed (p : BitProgram) (A d : ℕ) : (trial p A d).FixedAccess := by
  letI : (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment).FixedAccess := by
    unfold V5TightPathsRAM.TrialExtraction.fragment V5TightPathsRAM.TrialExtraction.endFragment
    infer_instance
  letI : TrialPacking.fragment.FixedAccess := by unfold TrialPacking.fragment TrialPacking.tagged; infer_instance
  unfold trial
  infer_instance

instance fragment_fixed (p : BitProgram) (A d C e : ℕ) : (fragment p A d C e).FixedAccess := by
  letI : (SolverReadout.fragment (trial p A d)).FixedAccess := V5NativeExactReadout.fixedAccess _ _
  letI : GridReadout.fragment.FixedAccess := by unfold GridReadout.fragment; infer_instance
  letI : (raw p A d C e).FixedAccess := by unfold raw; infer_instance
  unfold fragment
  infer_instance

structure Entry (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (N M : ℕ) (s : Mem) : Prop where
  inputN : s.index 41=N
  inputM : s.index 42=M
  dimensions : J.n=N ∧ J.m≤N+M
  rows : s.index 8=J.n
  cols : s.index 6=J.m
  cells : s.index 28=J.n*J.m
  stop : s.index 24=0
  zero : s.data 7=0
  floorFactor : s.data 6=phi
  centers : ∀ i : J.Agent, s.data (s.index 45+i.val)=b i
  values : ∀ (i : J.Agent) (g : J.Good), s.data (s.index 11+i.val*J.m+g.val)=J.v i g
  order : s.index 11+J.n*J.m ≤ s.index 45 ∧ s.index 45+J.n ≤ s.index 46 ∧ s.index 13+J.n ≤ s.index 45

end EF1FPO.StronglyPolynomial.PoweredGridService
