import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZGroupMinimum
import Mathlib.Data.Rat.Cast.Order

/-!
# Finite rational minimum for identical-good price groups

The rational HZ answer admits a direct finite infimum over each nonempty
group. This is the mathematical specification for a linear price scan. The
cast theorem identifies it with the real representative minimum used in the
manuscript's decoder.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {A : ℕ} {κ : Type*} [DecidableEq κ]

/-- Rational minimum price in the nonempty tag fiber of `g`. -/
def hzGroupMinimumPriceRatFinset (tag : Fin A → κ)
    (p : Fin A → ℚ) (g : Fin A) : ℚ :=
  (hzGoodGroup tag g).inf' (hzGoodGroup_nonempty tag g) p

/-- The finite rational minimum is the price of the real minimum-price
representative after embedding the rational prices in the real line. -/
theorem hzGroupMinimumPriceRatFinset_cast (tag : Fin A → κ)
    (p : Fin A → ℚ) (g : Fin A) :
    (hzGroupMinimumPriceRatFinset tag p g : ℝ) =
      hzGroupMinimumPrice tag (fun h => (p h : ℝ)) g := by
  let r := hzGroupRepresentative tag (fun h => (p h : ℝ)) g
  have hr : r ∈ hzGoodGroup tag g :=
    (Finset.exists_min_image (hzGoodGroup tag g)
      (fun h => (p h : ℝ)) (hzGoodGroup_nonempty tag g)).choose_spec.1
  have hle : hzGroupMinimumPriceRatFinset tag p g ≤ p r := by
    exact Finset.inf'_le p hr
  have hge : p r ≤ hzGroupMinimumPriceRatFinset tag p g := by
    apply (Finset.le_inf'_iff (hzGoodGroup_nonempty tag g) p).2
    intro h hh
    have hreal : (p r : ℝ) ≤ (p h : ℝ) :=
      (Finset.exists_min_image (hzGoodGroup tag g)
        (fun j => (p j : ℝ))
        (hzGoodGroup_nonempty tag g)).choose_spec.2 h hh
    exact_mod_cast hreal
  have heq : hzGroupMinimumPriceRatFinset tag p g = p r :=
    le_antisymm hle hge
  calc
    (hzGroupMinimumPriceRatFinset tag p g : ℝ) = (p r : ℝ) := by
      exact_mod_cast heq
    _ = hzGroupMinimumPrice tag (fun h => (p h : ℝ)) g := rfl

/-- The rational group minimum is no larger than the reported price of
any good in its group. -/
theorem hzGroupMinimumPriceRatFinset_le (tag : Fin A → κ)
    (p : Fin A → ℚ) (g h : Fin A)
    (hh : tag h = tag g) :
    hzGroupMinimumPriceRatFinset tag p g ≤ p h := by
  apply Finset.inf'_le p
  simpa [hzGoodGroup] using hh

end FairDivision.FE.Hardness
