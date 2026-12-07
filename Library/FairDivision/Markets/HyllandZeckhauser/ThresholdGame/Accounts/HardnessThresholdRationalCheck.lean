import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdRationalDecode
import Mathlib.Data.Rat.BigOperators

/-!
# Rational threshold-answer semantics

This finite rational predicate is suitable for a Boolean input/output codec.
Its equivalence to the real-embedded mathematical predicate follows by exact
casts of coordinate bounds and finite incoming-neighbor sums. `decide` gives
an executable Boolean checker; a uniform polynomial-time implementation in
the pinned complexity library remains a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace ThresholdGraph

variable {n : ℕ} (G : ThresholdGraph n)

/-- The threshold-answer inequalities entirely in rational arithmetic. -/
def IsRationalThresholdSolutionExact (κ : ℚ) (z : Fin n → ℚ) : Prop :=
  (∀ v, 0 ≤ z v ∧ z v ≤ 1) ∧
  ∀ v : Fin n,
    ((1 / 2 : ℚ) + κ < ∑ u ∈ G.inNeighbors v, z u → z v ≤ κ) ∧
    (∑ u ∈ G.inNeighbors v, z u < (1 / 2 : ℚ) - κ → 1 - κ ≤ z v)

/-- Finite rational decision procedure, with no machine-cost claim. -/
def checkRationalThresholdSolution (κ : ℚ) (z : Fin n → ℚ) : Bool :=
  decide ((∀ v, 0 ≤ z v ∧ z v ≤ 1) ∧
    ∀ v : Fin n,
      ((1 / 2 : ℚ) + κ < ∑ u ∈ G.inNeighbors v, z u → z v ≤ κ) ∧
      (∑ u ∈ G.inNeighbors v, z u < (1 / 2 : ℚ) - κ → 1 - κ ≤ z v))

theorem checkRationalThresholdSolution_eq_true_iff (κ : ℚ) (z : Fin n → ℚ) :
    G.checkRationalThresholdSolution κ z = true ↔
      G.IsRationalThresholdSolutionExact κ z := by
  simp only [checkRationalThresholdSolution, decide_eq_true_eq,
    IsRationalThresholdSolutionExact]

theorem rationalThresholdSolution_exact_iff_real (κ : ℚ) (z : Fin n → ℚ) :
    G.IsRationalThresholdSolutionExact κ z ↔
      G.IsRationalThresholdSolution κ z := by
  unfold IsRationalThresholdSolutionExact IsRationalThresholdSolution
    IsThresholdSolution
  have hsum (v : Fin n) :
      ((∑ u ∈ G.inNeighbors v, z u : ℚ) : ℝ) =
        ∑ u ∈ G.inNeighbors v, (z u : ℝ) := by
    norm_cast
  have hplus : (((1 / 2 : ℚ) + κ : ℚ) : ℝ) =
      (1 / 2 : ℝ) + (κ : ℝ) := by
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hminus : (((1 / 2 : ℚ) - κ : ℚ) : ℝ) =
      (1 / 2 : ℝ) - (κ : ℝ) := by
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have honeMinus : (((1 - κ : ℚ) : ℝ)) = 1 - (κ : ℝ) := by
    norm_cast
  have hlo (v : Fin n) : (0 ≤ z v) ↔ (0 ≤ (z v : ℝ)) := by
    norm_cast
  have hhi (v : Fin n) : (z v ≤ 1) ↔ ((z v : ℝ) ≤ 1) := by
    norm_cast
  have hreslo (v : Fin n) : (z v ≤ κ) ↔ ((z v : ℝ) ≤ (κ : ℝ)) := by
    norm_cast
  have hreshi (v : Fin n) : ((1 - κ : ℚ) ≤ z v) ↔
      (1 - (κ : ℝ) ≤ (z v : ℝ)) := by
    rw [← honeMinus]
    exact (Rat.cast_le (K := ℝ)).symm
  have hlarge (v : Fin n) :
      ((1 / 2 : ℚ) + κ < ∑ u ∈ G.inNeighbors v, z u) ↔
      ((1 / 2 : ℝ) + (κ : ℝ) <
        ∑ u ∈ G.inNeighbors v, (z u : ℝ)) := by
    rw [← hsum v, ← hplus]
    exact (Rat.cast_lt (K := ℝ)).symm
  have hsmall (v : Fin n) :
      (∑ u ∈ G.inNeighbors v, z u < (1 / 2 : ℚ) - κ) ↔
      (∑ u ∈ G.inNeighbors v, (z u : ℝ) <
        (1 / 2 : ℝ) - (κ : ℝ)) := by
    rw [← hsum v, ← hminus]
    exact (Rat.cast_lt (K := ℝ)).symm
  simp only [← hlo, ← hhi, ← hreslo, ← hreshi,
    ← hlarge, ← hsmall]

end ThresholdGraph
end FairDivision.FE.Hardness
