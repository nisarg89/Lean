import Lax109476Proofs.RationalArithmeticBounds

/-! The original rational min/max height proofs, shared without importing
the market-specific price decoder. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ThresholdMarketScale

open Lax109476Proofs.RationalArithmeticBounds

/-- Rational height is stable under taking either of two values. -/
theorem height_min (a b : ℚ) (H : ℕ)
    (ha : Height a H) (hb : Height b H) :
    Height (min a b) H := by
  rcases le_total a b with hab | hba
  · simpa [min_eq_left hab] using ha
  · simpa [min_eq_right hba] using hb

theorem height_max (a b : ℚ) (H : ℕ)
    (ha : Height a H) (hb : Height b H) :
    Height (max a b) H := by
  rcases le_total a b with hab | hba
  · simpa [max_eq_right hab] using hb
  · simpa [max_eq_left hba] using ha

end FairDivision.FE.Hardness.ThresholdMarketScale
