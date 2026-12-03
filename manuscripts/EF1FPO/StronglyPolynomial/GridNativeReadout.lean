import EF1FPO.StronglyPolynomial.GridRowEntry
import EF1FPO.StronglyPolynomial.SolverReadout
import EF1FPO.StronglyPolynomial.ConcreteExtraction
import EF1FPO.StronglyPolynomial.PoweredGridService

/-! Compose the uniform short-trial ROM, verified powered-grid rows, fixed
replay and packing, and exact products at the installed workspace. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridNativeReadout
open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem Safe factor)
open V5NativeShortQuery (budget capM Hit)
open V5ReplayPairRAM (cost)
open V5ReplayPairRAM.TrialReplay (roster searchBase ReplayReady ColdAt)
open V5ReplayPairRAM.TrialReplay.Layout (tape outputPorts)
open RuntimeWorkspace
open NativePrimitiveNames (gridCount gridFactors)

noncomputable def callClock (A d X Tpoint D n : ℕ) : ℕ :=
  2+((TrialPreparation.clockPolynomial A d).eval X+
    (Tpoint+(((ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D)+
      (V5ReplayRosterRAM.cost n D (cost D (capM n))+(12*limitCap D n+120+3)))))

theorem exists_controller :
    ∃ (p : BitProgram) (A d : ℕ) (_ : (PoweredGridService.trial p A d).FixedAccess),
      ∀ (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
        (root val rho weight X N V W B U Tpoint : ℕ) (s alloc loaded anchor : Mem) (clock : Polynomial ℕ),
        let n := J.n
        let D := gridCount J
        let F := factorBase root n
        let r := gridFactors J b phi
        let G := GridTrialPacket.gridSystem J b phi
        let L := callback F D n J.m X
        Placement true n J.m root val rho weight X s alloc →
        SolverLaunch.Ready F D n J.m X alloc loaded anchor →
        limitCap D n < val → val+n*J.m≤F → limitCap D n<F →
        GridRowEntry.Input J b phi val F V anchor →
        (∀ e, 0<r e) → (∀ e, anchor.data (factor F e.val)=r e) →
        (∀ e, ratBits (r e)≤B) → TrialBudget.Bound D n N A d → 4*N+3≤X →
        SolverResidence.TrialBudget D n X A d W → V5ShortTrialEnvelope.budget X≤W →
        V5CutoffRAM.width V J.m (n+1)≤W → 3+2*X≤W →
        (∀ k < V5EllipsoidNativeSearch.horizon D (capM n),
          V5NativeShortPoint.integerClock p (ShortRows.clock n X (GridCell.clock J)) D k
            (V5ShortScaleRAM.gridAt D k) n (budget A d n D k) ≤ Tpoint) →
        (∀ k < V5EllipsoidNativeSearch.horizon D (capM n), ∀ entry v z y,
          SolverResidence.PointReady r G (roster n D) F J.m X A d W anchor entry →
          V5NativeShortQuery.Snap (V5EllipsoidNativeSearch.horizon D (capM n)) k v →
          V5NativeShortPoint.IntegerCenterResult G id (V5NativeShortQuery.centre r G (roster n D) k)
            (V5ShortScaleRAM.gridAt D k) L entry v z y → ColdAt r G F W anchor.index k v) →
        V5NativeExactReadout.ResidentBudget n D U (callClock A d X Tpoint D n) B W clock → Safe W anchor →
        ∃ u t out, (SolverReadout.fragment (PoweredGridService.trial p A d)).Run
          (fun q => ratBits q≤W) anchor ((V5NativeExactReadout.timePoly clock).eval U) t ∧
          SolverResidence.Resident F D n J.m anchor u ∧
          V5NativeExactReadout.Readout G r outputPorts (stableScalars F D n J.m) stableIndices
            (Hit (tape n D F) 260) anchor u t out := by
  obtain ⟨p,A,d,controller⟩ := V5NativeShortQuery.shortTrial
  refine ⟨p,A,d,inferInstance,?_⟩
  intro J b phi root val rho weight X N V W B U Tpoint s alloc loaded anchor clock
  dsimp only
  intro geometry launch valHigh valEnd apart input positive factors small bounded room
    prepWide shortWide rawWide rowWide time cold readBudget safe
  let n := J.n
  let D := gridCount J
  let F := factorBase root n
  let r := gridFactors J b phi
  let G := GridTrialPacket.gridSystem J b phi
  let R := roster n D
  let L := callback F D n J.m X
  let S := stableScalars F D n J.m
  let ref := SolverResidence.Resident F D n J.m anchor
  let ready := SolverResidence.PointReady r G R F J.m X A d W anchor
  have dim : 2 ≤ D := by
    change 2 ≤ gridCount J
    rw [← GridTrialPacket.dimension J]
    unfold RuntimeWorkspace.dimension
    omega
  have space : 1024 ≤ F := by
    have h : 1024 ≤ limitCap D n := by
      unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout
        V5NativeSearchSetup.matrixOrigin
      dsimp
      omega
    exact h.trans apart.le
  have pre := SolverResidence.prepare r G R F J.m X A d W alloc loaded anchor J.hn launch apart prepWide
  have rows := GridRowEntry.rows J b phi root val rho weight X N A d V W s alloc loaded anchor
    geometry launch valHigh valEnd apart input positive bounded room shortWide rawWide rowWide
  have extract := V5ReplayPairRAM.TrialReplay.extract r G F J.m W L anchor.index ready apart dim positive cold
  obtain ⟨service,pack⟩ := V5ReplayPairRAM.TrialReplay.native_services r G F J.m W anchor.index ref apart
    positive (fun u present j hj => (present.index j hj).symm)
  have trialRun := controller r G R dim J.hn positive (V5NativeSearchSetup.layout D) L (tape n D F)
    V5ReplayPairRAM.TrialReplay.bases 260 (searchBase D n) (limitCap D n)
    S stableIndices ref ready (ReplayReady r G F W anchor.index)
    V5ReplayPairRAM.TrialReplay.service (TrialPreparation.fragment A d) GridTrialRows.fragment
    (V5TightPathsRAM.TrialExtraction.fragment ReplayRewire.fragment) TrialPacking.fragment
    pre rows time extract service pack (V5ReplayPairRAM.TrialReplay.status_safe n D F space)
  exact SolverReadout.run r G F J.m X W (callClock A d X Tpoint D n) B U alloc loaded anchor clock
    (PoweredGridService.trial p A d) launch trialRun dim space positive factors small readBudget safe

end EF1FPO.StronglyPolynomial.GridNativeReadout
