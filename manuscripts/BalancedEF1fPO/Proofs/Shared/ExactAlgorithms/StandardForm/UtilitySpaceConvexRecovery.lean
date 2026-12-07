import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceSemantics
import FairDivision.Computation.Optimization.Duality.BalancedPolytope

/-!
# Fractional allocations from finite integral utility vectors

The utility-space LP uses convex combinations of integral allocations. This
module recovers a balanced fractional allocation from nonnegative weights
summing to one and records linearity of each agent's utility. The separate
Birkhoff bridge still has to show that every feasible fractional improvement
can be represented by such a finite combination.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The fractional allocation obtained by mixing balanced integral
allocations with real coefficients. -/
def allocationMixture {n m c : ℕ}
    (family : Fin c → {A : Allocation n m // IsBalanced A}) (t : Fin c → ℝ) :
    Fin n → Fin m → ℝ :=
  ∑ j : Fin c, t j • integralFractional (family j).1

/-- Convex mixtures of balanced integral allocations are balanced fractional
allocations. -/
theorem allocationMixture_balanced {n m c : ℕ}
    (family : Fin c → {A : Allocation n m // IsBalanced A}) (t : Fin c → ℝ)
    (htnonneg : ∀ j, 0 ≤ t j)
    (htsum : ∑ j : Fin c, t j = 1) :
    IsBalancedFractional (allocationMixture family t) := by
  have h := (balancedFractionalSet_convex n m).sum_mem
    (t := (Finset.univ : Finset (Fin c)))
    (w := t) (z := fun j => integralFractional (family j).1)
    (by intro j _; exact htnonneg j)
    (by simpa using htsum)
    (by
      intro j _
      change IsBalancedFractional (integralFractional (family j).1)
      exact balanced_integral_fractional (family j).1 (family j).2)
  change allocationMixture family t ∈ balancedFractionalSet n m
  simpa [allocationMixture] using h

/-- Each agent's utility of the mixture is the same convex combination of
its integral utilities. -/
theorem fractionalValue_allocationMixture {n m c : ℕ}
    (v : Fin n → Fin m → ℝ)
    (family : Fin c → {A : Allocation n m // IsBalanced A}) (t : Fin c → ℝ)
    (i : Fin n) :
    fractionalValue v (allocationMixture family t) i =
      ∑ j : Fin c, t j * additiveValue v i (bundle (family j).1 i) := by
  unfold fractionalValue allocationMixture
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ g : Fin m,
      (∑ j : Fin c, t j * integralFractional (family j).1 i g) * v i g) =
        ∑ j : Fin c, t j *
          (∑ g : Fin m, integralFractional (family j).1 i g * v i g) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ j : Fin c, t j *
          additiveValue v i (bundle (family j).1 i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← fractionalValue_integral]
      rfl

end FairDivision.FE
