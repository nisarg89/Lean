import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalGroupMinimum
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdRationalCheck
import Mathlib.Data.Rat.Cast.Order

/-!
# Rational form of the minimum-price threshold decoder

A restricted-HZ answer word reports rational prices. The manuscript's price
formula can therefore be evaluated in rational arithmetic, yielding the
rational threshold word needed by the finite search reduction. The chosen
minimum-price group representative is the same one used by the real decoder,
so the two answers agree exactly after casting to reals.

The representative is a mathematical finite choice. A costed scan of the
group is a separate machine-level proof obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The rational price at the same least-price group representative used
by the real threshold decoder. -/
noncomputable def highGroupMinimumPriceRat (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) : ℚ :=
  hzGroupMinimumPriceRatFinset (s.marketGoodGroupTag G hG) p
    ((s.goodEquivFin G hG) (s.highGoodRepresentative G v))

/-- The rational group minimum casts to the real group minimum exactly. -/
theorem highGroupMinimumPriceRat_cast (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    (s.highGroupMinimumPriceRat G hG p v : ℝ) =
      s.highGroupMinimumPrice G hG (fun g => (p g : ℝ)) v := by
  exact hzGroupMinimumPriceRatFinset_cast
    (s.marketGoodGroupTag G hG) p
    ((s.goodEquivFin G hG) (s.highGoodRepresentative G v))

/-- Rational clipping to the unit interval. -/
def clipUnitRat (t : ℚ) : ℚ := max 0 (min 1 t)

/-- Rational clipping commutes with embedding into the real line. -/
theorem clipUnitRat_cast (t : ℚ) :
    (clipUnitRat t : ℝ) = clipUnit (t : ℝ) := by
  simp only [clipUnitRat, clipUnit, Rat.cast_max, Rat.cast_min,
    Rat.cast_zero, Rat.cast_one]

/-- The exact rational decoder of a rational HZ price word. -/
noncomputable def decodeThresholdRat (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) : ℚ :=
  clipUnitRat ((s.highGroupMinimumPriceRat G hG p v -
    s.lowerEndpoint) / (s.upperEndpoint - s.lowerEndpoint))

/-- The rational decoder expresses precisely the manuscript's real price
formula, with no rounding of its threshold coordinates. -/
theorem decodeThresholdRat_cast (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    (s.decodeThresholdRat G hG p v : ℝ) =
      s.decodeThreshold G hG (fun g => (p g : ℝ)) v := by
  unfold decodeThresholdRat decodeThreshold
  rw [clipUnitRat_cast]
  simp only [Rat.cast_div, Rat.cast_sub,
    s.highGroupMinimumPriceRat_cast G hG p v]

/-- The rational decoder always supplies a valid threshold coordinate. -/
theorem decodeThresholdRat_bounds (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    0 ≤ s.decodeThresholdRat G hG p v ∧
      s.decodeThresholdRat G hG p v ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- Once the manuscript's local price implications are established for a
rational HZ answer, its rational decoder is a threshold-game solution. -/
theorem rationalThresholdSolution_of_localImplications
    (hG : G.IsAdmissible) (κ : ℚ)
    (p : Fin (s.marketSize G) → ℚ)
    (hlocal : ∀ v,
      s.LocalThresholdImplications G hG (κ : ℝ)
        (fun g => (p g : ℝ)) v) :
    G.IsRationalThresholdSolution κ (s.decodeThresholdRat G hG p) := by
  unfold ThresholdGraph.IsRationalThresholdSolution
  have hreal := s.thresholdSolution_of_localImplications G hG
    (κ : ℝ) (fun g => (p g : ℝ)) hlocal
  simpa only [s.decodeThresholdRat_cast G hG p] using hreal

end ThresholdMarketScale
end FairDivision.FE.Hardness
