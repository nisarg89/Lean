import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZGroupMinimum
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic

/-!
# Idempotence of finite group-minimum price equalization

The minimum-price vector is constant on each role fiber. Applying the same
operation again therefore changes no price. This connects the market's
actual equalized prices to the `highGroupMinimumPrice` read by the threshold
decoder.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Taking group minima twice is the same as taking them once. -/
theorem hzGroupMinimumPrice_idempotent
    {A : ℕ} {κ : Type*} [DecidableEq κ]
    (tag : Fin A → κ) (p : Fin A → ℝ) (g : Fin A) :
    hzGroupMinimumPrice tag (hzGroupMinimumPrice tag p) g =
      hzGroupMinimumPrice tag p g := by
  change hzGroupMinimumPrice tag p
    (hzGroupRepresentative tag (hzGroupMinimumPrice tag p) g) =
      hzGroupMinimumPrice tag p g
  exact hzGroupMinimumPrice_eq_of_tag tag p
    (hzGroupRepresentative tag (hzGroupMinimumPrice tag p) g) g
    (hzGroupRepresentative_tag tag (hzGroupMinimumPrice tag p) g)

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The decoder's high-group price of the equalized market equals the
minimum high-group price of the original market. -/
theorem highGroupMinimumPrice_equalized_idempotent
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℝ) (v : Fin n) :
    s.highGroupMinimumPrice G hG
      (hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p) v =
    s.highGroupMinimumPrice G hG p v := by
  unfold highGroupMinimumPrice
  exact hzGroupMinimumPrice_idempotent
    (s.marketGoodGroupTag G hG) p
    ((s.goodEquivFin G hG) (s.highGoodRepresentative G v))

end ThresholdMarketScale
end FairDivision.FE.Hardness
