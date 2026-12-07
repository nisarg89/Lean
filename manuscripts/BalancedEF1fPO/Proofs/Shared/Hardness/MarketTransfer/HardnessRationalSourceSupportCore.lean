import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathMoveBasic

/-! # The original rational allowed-edge support interpretation, shared once -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalPathMove

/-- Cast a supported rational source matrix to the real allowed-edge
relation at the paper's cutoff prices. -/
theorem rationalSourceSupport_cast {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Z : Fin n → Fin n → ℚ)
    (hZ : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Z) :
    SupportedOn
      (fun i g => (q g : ℝ) = 0 ∨
        0 < (u i g : ℝ))
      (fun i g => (Z i g : ℝ)) := by
  intro i g hentry
  have hz : Z i g ≠ 0 := by
    intro hzero
    apply hentry
    change (Z i g : ℝ) = 0
    exact_mod_cast hzero
  rcases hZ i g hz with hq | hu
  · exact Or.inl (by exact_mod_cast hq)
  · exact Or.inr (by exact_mod_cast hu)

end FairDivision.FE.Hardness
