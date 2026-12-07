import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPDualRows
import Mathlib.Tactic

/-!
# Rational common-dual objective and supporting slack

The LP dual objective is the sum of buyer slacks for a matching
allocation. This is the exact arithmetic identity needed to compare
the parsed solver certificate with the manuscript's robust gain bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram

/-- Exact rational spending of buyer `i` at item prices `p`. -/
def spendingRat {A : ℕ}
    (p : Fin A → ℚ)
    (x : Fin A → Fin A → ℚ)
    (i : Fin A) : ℚ :=
  ∑ g : Fin A, x i g * p g

/-- Exact supporting-price slack at the incumbent allocation. -/
def slackRat {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (α ξ p : Fin A → ℚ) (i : Fin A) : ℚ :=
  ξ i + spendingRat p x i - α i * ownUtility w x i

/-- A matching spends the total of all prices, also over rationals. -/
theorem sum_spendingRat_eq_prices {A : ℕ}
    (p : Fin A → ℚ)
    (x : Fin A → Fin A → ℚ)
    (hcol : ∀ g, (∑ i : Fin A, x i g) = 1) :
    (∑ i : Fin A, spendingRat p x i) =
      ∑ g : Fin A, p g := by
  simp only [spendingRat]
  rw [Finset.sum_comm]
  calc
    (∑ g : Fin A, ∑ i : Fin A, x i g * p g) =
        ∑ g : Fin A, (∑ i : Fin A, x i g) * p g := by
          simp only [Finset.sum_mul]
    _ = ∑ g : Fin A, p g := by
          apply Finset.sum_congr rfl
          intro g _
          rw [hcol g]
          ring

/-- The exact solver dual objective in the paper's buyer/good split. -/
theorem dualValue_program_eq {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ) :
    dualValue (program w x) dual =
      (∑ i : Fin A, potential dual i) +
      (∑ g : Fin A, price dual g) -
      (∑ i : Fin A, weight dual i * ownUtility w x i) := by
  classical
  unfold dualValue program
  rw [← Equiv.sum_comp (rowEquiv A)
    (fun j : Fin (Fintype.card (CommonLPRow A)) =>
      bound w x ((rowEquiv A).symm j) * dual j)]
  simp [bound, Fintype.sum_sum_type,
    potential, price, weight, Finset.sum_neg_distrib, mul_comm,
    sub_eq_add_neg]

/-- For a matching incumbent, total rational slack equals the exact
LP dual objective. -/
theorem sum_slackRat_eq_dualValue {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (dual : Fin (Fintype.card (CommonLPRow A)) → ℚ)
    (hcol : ∀ g, (∑ i : Fin A, x i g) = 1) :
    (∑ i : Fin A,
      slackRat w x (weight dual) (potential dual)
        (price dual) i) =
      dualValue (program w x) dual := by
  rw [dualValue_program_eq]
  simp only [slackRat, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [sum_spendingRat_eq_prices (price dual) x hcol]

end RationalCommonLP
end FairDivision.FE.Hardness
