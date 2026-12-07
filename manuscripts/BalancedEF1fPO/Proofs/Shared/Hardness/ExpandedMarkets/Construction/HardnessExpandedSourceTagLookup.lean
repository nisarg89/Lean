import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagArray
import Mathlib.Tactic

/-!
# Numeric lookup of a three-value source cell

The copied-market producer reads the source tag array with ordinary
natural row and column registers. The default branch makes the lookup
total on malformed indices; promised source indices hit the exact
canonical row-major cell.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The total lookup remains within the three-value tag range when
the represented input array is canonical. -/
theorem sourceTagAtNat_canonical_le_two
    {n : ℕ} (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (i h : Fin n) :
    sourceTagAtNat n (sourceTagArrayWords sourceTag)
      i.val h.val ≤ 2 := by
  rw [sourceTagAtNat_canonical]
  exact htag i h

end FairDivision.FE.Hardness
