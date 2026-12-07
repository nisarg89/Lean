import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedRationalSourceColumns
import Mathlib.Tactic

/-!
# Rational supported completion of the source allocation

For rational copied-market data, the manuscript's selected-column,
zero-price-column, and matched row-correction stages have a rational
output. The matrix is doubly stochastic, supported on allowed source
edges, and has the paper's quantitative correction bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalColumnFill
open RationalPathMove

/-- Rational three-stage supported source completion. -/
theorem exists_supportedSourceCompletionRat {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (f : Fin n → Fin n)
    (hfInjective : Function.Injective f)
    (hfAllowed : ∀ g,
      q g = 0 ∨ 0 < u (f g) g) :
    ∃ Yfull Z : Fin n → Fin n → ℚ,
      IsColumnStochasticRat Yfull ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      IsColumnStochasticRat Z ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Yfull i g : ℝ)|) ≤
        2 * n *
          ((∑ i : Fin n,
            rowSurplus (fun a g => (Y a g : ℝ)) i) +
            (∑ g ∈ Finset.univ.filter
                (fun g : Fin n => q g ≠ 0),
              columnShortfall (fun a h => (Y a h : ℝ)) g)) := by
  classical
  let Yfull := fillSourceColumnsRat Y q f
  obtain ⟨hYfull, hYfullSupport, hmono,
      hsurplus, _hprice⟩ :=
    fillSourceColumnsRat_spec u q Y f
      hYnonneg hcol hSupport hfAllowed
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f hfInjective.bijective_of_finite
  have he : ∀ g,
      q g = 0 ∨ 0 < u (e g) g := hfAllowed
  obtain ⟨Z, hZ, hZsupport, hZrow, hZcost⟩ :=
    exists_supportedMatchingCorrectionRat
      (fun i g => q g = 0 ∨ 0 < u i g)
      e he Yfull hYfull hYfullSupport
  refine ⟨Yfull, Z, hYfull, hYfullSupport,
    hmono, hZ, hZsupport, hZrow, ?_⟩
  exact hZcost.trans
    (mul_le_mul_of_nonneg_left hsurplus
      (by positivity))

end FairDivision.FE.Hardness
