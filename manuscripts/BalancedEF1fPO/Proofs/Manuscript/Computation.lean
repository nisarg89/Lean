import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndivisibleTimeResult
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleTimeResult
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptActualReduction
import ArithmeticPrograms.Machines.CanonicalWordTime
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.CurrentFixedRatioHardness
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessEndOfLineDivisiblePublicFP
import FairDivision.Markets.Matching.DivisibleSupportedFace
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Divisible.DivisibleUniformRuntimeData
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoOwnerWords
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.UniformBinaryLengthExport
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.UniformIndivisibleRuntimeData
import ArithmeticPrograms.Machines.FinitePointwiseRuntime

/-! Computational statements for rational additive mixed manna. The PPAD relations
use ordinary binary input and allocation words. The algorithm bounds count steps
of a single finite machine. The constants precede the dimensions and input table. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Main

open Lax759944.BinaryWordEncoding

/-- Theorem 2. The output includes swap envy-freeness whenever n divides m. -/
theorem balanced_membership :
    SpernerPublicAllocationRelation.relation ∈ GameTheory.Complexity.PPAD := by
  exact ManuscriptActualReduction.membership

/-- Theorem 3. Four separate promised problems cover goods in [0,1] and chores
in [-2,-1], each with either deletion fairness or swap envy-freeness and fPO. -/
theorem restricted_hardness : FEBlueprint.CurrentExactHardness.ExactHardnessStatement := by
  exact FEBlueprint.CurrentExactHardness.FixedRatio.exact_hardness_from_old_promised
    GameTheory.Complexity.endOfLineRelation_PPADHard
    Hardness.EndOfLineDivisiblePublicFP.alphabetScale
    Hardness.EndOfLineDivisiblePublicFP.fairnessError
    (Hardness.DivisiblePublicRelations.fairnessError_pos
      Hardness.EndOfLineDivisiblePublicFP.targetError_pos)
    (Hardness.EndOfLineDivisiblePublicFP.publicReduction false)
    (Hardness.EndOfLineDivisiblePublicFP.public_source_valid false)

/-- Theorem 4. The owner list represents the allocation for the original values. -/
theorem indivisible_algorithm :
    ∃ (C a d : ℕ) (solve : UniformIndivisibleRuntime.Input → List ℕ),
      Optimization.CanonicalWordTime.Computer UniformIndivisibleRuntime.words solve
        (fun input => FixedAgentUniformWorkBounds.bitEnvelope C a d input.n input.m
          (bitSize (UniformIndivisibleRuntime.words input))) ∧
      ∀ input : UniformIndivisibleRuntime.Input, ∃ A : Allocation input.n input.m,
        solve input = 1 :: rationalParetoOwnerWords A ∧ IsBalanced A ∧
        IsEF11 (additiveAsBundleValue (fun i g => (input.values i g : ℝ))) A ∧
        IsConstrainedFPO (fun i g => (input.values i g : ℝ)) A ∧
        (input.n ∣ input.m → IsSwapEF (fun i g => (input.values i g : ℝ)) A) := by
  exact IndivisibleTimeResult.certified

/-- Theorem 5. The rational output has exact equal mass, exact envy-freeness,
and Pareto optimality against all real equal-mass competitors. -/
theorem divisible_algorithm :
    ∃ (C a d : ℕ) (solve : DivisibleUniformRuntime.Input → List ℕ),
      Optimization.CanonicalWordTime.Computer DivisibleUniformRuntime.words solve
        (fun input => FixedAgentUniformWorkBounds.bitEnvelope C a d input.n input.table.m
          (bitSize (DivisibleUniformRuntime.words input))) ∧
      ∀ input : DivisibleUniformRuntime.Input, ∃ y : Fin input.n → Fin input.table.m → ℚ,
        solve input = 1 :: Lax109476Proofs.WordDecoding.encodeRows y ∧
        IsEqualMassFractional (fun i g => (y i g : ℝ)) ∧
        IsDivisibleEF (fun i g => (input.table.values i g : ℝ)) (fun i g => (y i g : ℝ)) ∧
        IsDivisiblePO (fun i g => (input.table.values i g : ℝ)) (fun i g => (y i g : ℝ)) := by
  exact DivisibleTimeResult.certified

end FairDivision.FE.MixedManna.Main
