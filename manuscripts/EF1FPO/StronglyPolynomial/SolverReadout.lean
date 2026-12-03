import EF1FPO.StronglyPolynomial.AcceptedProducts
import EF1FPO.StronglyPolynomial.SolverResidence
import EF1FPO.StronglyPolynomial.NativeExactReadout

/-! The physically retained factors and headers turn the checked numerical hit
into the exact products readout. The roster's cover is universal. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.SolverReadout
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem layout base factor)
open V5NativeShortQuery (System source Hit capM)
open V5ReplayPairRAM.TrialReplay.Layout (tape outputPorts OutputAt product_resident)
open V5TightPathsRAM.Reader (roster)
open RuntimeWorkspace (limitCap stableScalars stableIndices)

def fragment (trial : Fragment) : Fragment :=
  V5NativeExactReadout.fragment trial outputPorts

theorem run {D n : ℕ} (r : Fin D → ℚ) (G : System n D)
    (F goods X W T B U : ℕ) (allocated loaded anchor : Mem) (clock : Polynomial ℕ)
    (trial : Fragment) [trial.FixedAccess]
    (launch : SolverLaunch.Ready F D n goods X allocated loaded anchor)
    (native : V5EllipsoidNativeSearch.ResidentShortTrial r (source G (roster n D)) (layout D)
      (base D (capM n) n (V5EllipsoidNativeSearch.limit D (capM n))) (limitCap D n)
      (stableScalars F D n goods) stableIndices T W
      (SolverResidence.Resident F D n goods anchor) (Hit (tape n D F) 260) trial)
    (two : 2 ≤ D) (large : 1024 ≤ F) (positive : ∀ e, 0 < r e)
    (trueFactors : ∀ e : Fin D, anchor.data (factor F e.val) = r e)
    (small : ∀ e, ratBits (r e) ≤ B) (bounds : V5NativeExactReadout.ResidentBudget n D U T B W clock)
    (safe : V5NativeSearchSetup.Safe W anchor) :
    ∃ u t out, (fragment trial).Run (fun q => ratBits q ≤ W) anchor
      ((V5NativeExactReadout.timePoly clock).eval U) t ∧
      SolverResidence.Resident F D n goods anchor u ∧
      V5NativeExactReadout.Readout G r outputPorts (stableScalars F D n goods)
        stableIndices (Hit (tape n D F) 260) anchor u t out := by
  let S := stableScalars F D n goods
  let I := stableIndices
  let h := Hit (tape n D F) 260
  let resident := SolverResidence.Resident F D n goods anchor
  let src := source G (roster n D)
  let geo := layout D
  let R := outputPorts
  let B0 := base D (capM n) n (V5EllipsoidNativeSearch.limit D (capM n))
  let cap := limitCap D n
  have api : V5NativeExactReadout.ResidentQueryVerified G r src geo B0 cap S I T W resident h trial :=
    ⟨V5NativeShortQuery.source_spec G _ (V5TightPathsRAM.Universal.covers G),native⟩
  have setup : V5NativeExactReadout.Setup r (tape n D F).encode R geo B0 cap S I
      (fun y t => resident t ∧ h y t) anchor := by
    refine ⟨launch.work,launch.step,launch.quota,?_⟩
    intro y t ht
    have out : OutputAt n D F t :=
      ⟨(ht.1.index 76 (by simp [RuntimeWorkspace.stableIndices,RuntimeWorkspace.stableIndexList])).trans launch.agents,
        (ht.1.index 612 (by simp [RuntimeWorkspace.stableIndices,RuntimeWorkspace.stableIndexList])).trans launch.aliases.left,
        (ht.1.index 668 (by simp [RuntimeWorkspace.stableIndices,RuntimeWorkspace.stableIndexList])).trans launch.aliases.output⟩
    have values (e : Fin D) : t.data (factor F e.val) = r e := by
      have atWord : factor F e.val ∈ S := by
        exact .inr (.inl ⟨Nat.le_add_right _ _,Nat.add_lt_add_left e.isLt _⟩)
      exact (ht.1.scalar _ atWord).trans (trueFactors e)
    exact product_resident F t y.paths r large out ht.2 values
  exact V5NativeExactReadout.run_resident_framed G r src (tape n D F).encode R geo B0 cap S I clock resident
    h trial api two positive small bounds anchor safe (SolverResidence.initial F D n goods anchor)
    (SolverResidence.follows F D n goods anchor) setup

end EF1FPO.StronglyPolynomial.SolverReadout
