import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentCandidateCoverage
import FairDivision.Computation.Optimization.Convexity.PotentialSpread
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PerturbationEfficiency

/-!
# Bounding the supporting row potentials for fixed-agent face search

The manuscript shifts all row potentials by the value at one anchor agent.
Every agent receives an item when `n ≤ m`, so an allocation supported by
itemwise adjusted-score maxima bounds each potential difference by twice
the largest weighted singleton value. The shift preserves every argmax set.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Shift row potentials so the anchor coordinate is zero. -/
def anchoredPotentials {n : ℕ} (ξ : Fin n → ℝ) (anchor : Fin n) :
    Fin n → ℝ :=
  fun i => ξ i - ξ anchor

theorem anchoredPotentials_anchor {n : ℕ} (ξ : Fin n → ℝ)
    (anchor : Fin n) : anchoredPotentials ξ anchor anchor = 0 := by
  simp [anchoredPotentials]

/-- A common row-potential shift leaves all maximizing-recipient sets
unchanged. -/
theorem realMaximizingAgents_anchoredPotentials {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (anchor : Fin n) (g : Fin m) :
    realMaximizingAgents w α (anchoredPotentials ξ anchor) g =
      realMaximizingAgents w α ξ g := by
  classical
  ext i
  simp only [realMaximizingAgents, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hi j
    have h := hi j
    dsimp [anchoredPotentials] at h
    linarith
  · intro hi j
    have h := hi j
    dsimp [anchoredPotentials]
    linarith

/-- Supporting a balanced allocation with every row nonempty bounds the
spread of the row potentials. -/
theorem supportingPotentials_abs_sub_le {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (w : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (V : ℝ) (hV : ∀ i g, |α i * (w i g : ℝ)| ≤ V)
    (hsupport : A ∈ supportedAssignments (realMaximizingAgents w α ξ))
    (i j : Fin n) : |ξ i - ξ j| ≤ 2 * V := by
  have hle (a b : Fin n) : ξ a - ξ b ≤ 2 * V := by
    obtain ⟨g, hg⟩ := balanced_bundle_nonempty hn hmn A hA a
    have hAg : A g = a := by simpa only [bundle, Finset.mem_filter,
      Finset.mem_univ, true_and] using hg
    have hmem := (Fintype.mem_piFinset.mp hsupport) g
    have ha : a ∈ realMaximizingAgents w α ξ g := by
      simpa only [hAg] using hmem
    have haMax : ∀ j : Fin n,
        α j * (w j g : ℝ) - ξ j ≤
          α a * (w a g : ℝ) - ξ a := by
      simpa only [realMaximizingAgents, Finset.mem_filter,
        Finset.mem_univ, true_and] using ha
    have hcomp := haMax b
    have hupper := (abs_le.mp (hV a g)).2
    have hlower := (abs_le.mp (hV b g)).1
    linarith
  apply abs_le.mpr
  constructor
  · have h := hle j i
    linarith
  · exact hle i j

/-- In particular, anchoring one potential yields a bounded box while
preserving the supported assignment. -/
theorem exists_anchored_bounded_support {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (w : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (V : ℝ) (hV : ∀ i g, |α i * (w i g : ℝ)| ≤ V)
    (hsupport : A ∈ supportedAssignments (realMaximizingAgents w α ξ))
    (anchor : Fin n) :
    ∃ ζ : Fin n → ℝ,
      ζ anchor = 0 ∧
      (∀ i, |ζ i| ≤ 2 * V) ∧
      A ∈ supportedAssignments (realMaximizingAgents w α ζ) := by
  refine ⟨anchoredPotentials ξ anchor,
    anchoredPotentials_anchor ξ anchor, ?_, ?_⟩
  · intro i
    exact supportingPotentials_abs_sub_le hn hmn w α ξ A hA
      V hV hsupport i anchor
  · have hsets :
        realMaximizingAgents w α (anchoredPotentials ξ anchor) =
          realMaximizingAgents w α ξ := by
      funext g
      exact realMaximizingAgents_anchoredPotentials w α ξ anchor g
    simpa only [hsets] using hsupport

/-- A normalized nonnegative welfare vector never increases an absolute
singleton-value bound. -/
theorem normalizedWeightedValue_abs_le {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin n, α i = 1)
    (V : ℝ) (hV : ∀ i g, |(w i g : ℝ)| ≤ V)
    (i : Fin n) (g : Fin m) :
    |α i * (w i g : ℝ)| ≤ V := by
  have hone := normalizedWeight_le_one α hα hsum i
  rw [abs_mul, abs_of_nonneg (hα i)]
  exact (mul_le_mul_of_nonneg_right hone (abs_nonneg _)).trans
    (by simpa using hV i g)

/-- The normalized witness therefore has a supporting potential vector
inside the manuscript's bounded anchored box. -/
theorem exists_boxed_support_of_normalized_witness {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (w : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin n, α i = 1)
    (V : ℝ) (hV : ∀ i g, |(w i g : ℝ)| ≤ V)
    (hsupport : A ∈ supportedAssignments (realMaximizingAgents w α ξ))
    (anchor : Fin n) :
    ∃ ζ : Fin n → ℝ,
      ζ anchor = 0 ∧
      (∀ i, |ζ i| ≤ 2 * V) ∧
      A ∈ supportedAssignments (realMaximizingAgents w α ζ) := by
  exact exists_anchored_bounded_support hn hmn w α ξ A hA V
    (normalizedWeightedValue_abs_le w α hα hsum V hV)
    hsupport anchor

/-- A perturbation of an integer table by at most one stays in the
manuscript's singleton-value box `U = V + 1`. -/
theorem perturbedIntegerSingleton_abs_le {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (w : Fin n → Fin m → ℚ)
    (V : ℕ) (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (η : ℝ) (hη : η ≤ 1)
    (hclose : ∀ i g, |(w i g : ℝ) - (v i g : ℝ)| ≤ η)
    (i : Fin n) (g : Fin m) :
    |(w i g : ℝ)| ≤ (V : ℝ) + 1 := by
  have hvR : |(v i g : ℝ)| ≤ (V : ℝ) := by
    exact_mod_cast hv i g
  have htriangle : |(w i g : ℝ)| ≤
      |(w i g : ℝ) - (v i g : ℝ)| + |(v i g : ℝ)| := by
    have h := abs_add_le ((w i g : ℝ) - (v i g : ℝ)) (v i g : ℝ)
    simpa only [sub_add_cancel] using h
  linarith [hclose i g]

end FairDivision.FE
