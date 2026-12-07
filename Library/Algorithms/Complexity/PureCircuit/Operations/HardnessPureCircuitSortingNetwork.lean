import AKS.Bitonic.Shrink
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitNetworkCounts

/-!
# Adapter from a checked bitonic network to the FE sorting stage

The imported bitonic network is fixed from the wire count, sorts every
linearly ordered value type, and has polynomially many comparators. The
paper-specific robust gate-list realization remains separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Translate one checked external comparator to the paper's fixed step. -/
def aksComparatorStep {K : ℕ} (c : Comparator K) : ComparatorStep K :=
  ⟨c.i, c.j, ne_of_lt c.h⟩

/-- The ideal paper comparator executes the same min/max operation. -/
theorem aksComparatorStep_idealStep_eq_apply {K : ℕ}
    (c : Comparator K) (x : Fin K → PureValue) :
    (aksComparatorStep c).idealStep x = c.apply x := by
  rw [ComparatorStep.idealStep_eq_minMax]
  rfl

/-- The two evaluators agree on every fixed comparator list. -/
theorem idealNetwork_map_aksComparatorStep {K : ℕ}
    (cs : List (Comparator K)) (x : Fin K → PureValue) :
    idealNetwork (cs.map aksComparatorStep) x =
      cs.foldl (fun acc c => c.apply acc) x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, List.foldl_cons]
      change idealNetwork (cs.map aksComparatorStep)
        ((aksComparatorStep c).idealStep x) =
          cs.foldl (fun acc c => c.apply acc) (c.apply x)
      rw [aksComparatorStep_idealStep_eq_apply]
      exact ih (c.apply x)

/-- A fixed sorting network for any paper copy count. -/
def paperBitonicSteps (K : ℕ) : List (ComparatorStep K) :=
  ((bitonicNetwork K).comparators).map aksComparatorStep

/-- The ideal paper run of the checked bitonic network is sorted. -/
theorem paperBitonicSteps_monotone (K : ℕ)
    (x : Fin K → PureValue) :
    Monotone (idealNetwork (paperBitonicSteps K) x) := by
  change Monotone (idealNetwork
    ((bitonicNetwork K).comparators.map aksComparatorStep) x)
  rw [idealNetwork_map_aksComparatorStep]
  exact (bitonicNetwork_sorts K) PureValue x

/-- The fixed bitonic network has at most a cubic number of comparators.
This loose polynomial bound is enough for the FE search reduction. -/
theorem paperBitonicSteps_length_le_cube (K : ℕ) :
    (paperBitonicSteps K).length ≤ K ^ 3 := by
  have hsize := size_le_half_n_mul_depth
    (bitonicNetwork K)
  have hdepth := bitonicNetwork_depth_le K
  have hpow : K ≤ 2 ^ K := by
    have htwok : 2 * K ≤ 2 ^ K := Nat.mul_le_pow (by decide) K
    omega
  have hclog : Nat.clog 2 K ≤ K := Nat.clog_le_of_le_pow hpow
  have hsq : (Nat.clog 2 K) ^ 2 ≤ K ^ 2 :=
    Nat.pow_le_pow_left hclog 2
  have hsize2 : 2 * (bitonicNetwork K).size ≤
      K * (Nat.clog 2 K) ^ 2 :=
    hsize.trans (Nat.mul_le_mul_left K hdepth)
  have hsize3 : 2 * (bitonicNetwork K).size ≤ K ^ 3 := by
    calc
      _ ≤ K * (Nat.clog 2 K) ^ 2 := hsize2
      _ ≤ K * K ^ 2 := Nat.mul_le_mul_left K hsq
      _ = K ^ 3 := by ring
  have hlength : (paperBitonicSteps K).length =
      (bitonicNetwork K).size := by
    simp [paperBitonicSteps, ComparatorNetwork.size]
  omega

end FairDivision.FE.Hardness
