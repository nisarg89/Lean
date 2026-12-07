import FairDivision.Finite.ExactFairness.SupportedTransportationMatchingCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAllowedMatching

/-!
# Supported row correction for the FE source market

The manuscript's allowed-edge Hall matching supplies the diagonal for
the generic quantitative transport correction. This module records
the resulting restricted source allocation in the original good labels.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Given an allowed perfect matching, a complete source fractional
allocation supported on zero-price or positive-value edges can be made
doubly stochastic at cost bounded by its row surplus. -/
theorem exists_supportedSourceCorrection {n : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ)
    (hY : FairDivision.Finite.IsColumnStochastic Y)
    (hSupport : FairDivision.Finite.SupportedOn
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (f : Fin n → Fin n) (hfInjective : Function.Injective f)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g) :
    ∃ Z : Fin n → Fin n → ℝ,
      FairDivision.Finite.IsColumnStochastic Z ∧
      FairDivision.Finite.SupportedOn
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, FairDivision.Finite.rowMass Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) ≤
        2 * n * (∑ i : Fin n,
          FairDivision.Finite.rowSurplus Y i) := by
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f hfInjective.bijective_of_finite
  have he : ∀ g, q g = 0 ∨ 0 < u (e g) g := hfAllowed
  exact FairDivision.Finite.exists_supported_doublyStochastic_near
    (fun i g => q g = 0 ∨ 0 < u i g) e he Y hY hSupport

end FairDivision.FE.Hardness
