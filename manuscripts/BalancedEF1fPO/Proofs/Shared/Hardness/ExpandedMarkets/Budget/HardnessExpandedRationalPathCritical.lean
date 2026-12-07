import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathCapacityFacts
import FairDivision.Finite.ExactFairness.SupportedTransportationBottleneck
import Mathlib.Tactic

/-!
# Critical rational path capacity

The chosen rational transfer exhausts a source surplus, fills a sink
deficit, or zeros a positive path edge. This finite alternative is the
strict progress certificate for the decoder's row balancing loop.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- The rational minimum path capacity is attained by an actual arc. -/
theorem pathBottleneckRat_attained {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) (tail : List (Fin n))
    (hne : tail ≠ []) :
    ∃ a b : Fin n, PathArc start tail a b ∧
      pathBottleneckRat K start tail = K a b := by
  obtain ⟨a, b, hArc, hEq⟩ :=
    pathBottleneck_attained
      (fun i j => (K i j : ℝ)) start tail hne
  refine ⟨a, b, hArc, ?_⟩
  rw [← pathBottleneckRat_cast] at hEq
  exact_mod_cast hEq

/-- Every critical transfer makes one of the finite progress events
happen exactly, with no appeal to a real-valued choice. -/
theorem criticalPathAmountRat_alternative {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n))
    (hne : tail ≠ []) :
    criticalPathAmountRat K start sink tail =
        (∑ g : Fin n, K start g) - 1 ∨
      criticalPathAmountRat K start sink tail =
        1 - ∑ g : Fin n, K sink g ∨
      ∃ a b : Fin n, PathArc start tail a b ∧
        criticalPathAmountRat K start sink tail = K a b := by
  let s : ℚ := (∑ g : Fin n, K start g) - 1
  let t : ℚ := 1 - ∑ g : Fin n, K sink g
  let b : ℚ := pathBottleneckRat K start tail
  change min s (min t b) = s ∨
    min s (min t b) = t ∨
      ∃ a c : Fin n, PathArc start tail a c ∧
        min s (min t b) = K a c
  rcases le_total s (min t b) with hs | hs
  · exact Or.inl (min_eq_left hs)
  rcases le_total t b with ht | ht
  · exact Or.inr (Or.inl (by rw [min_eq_right hs, min_eq_left ht]))
  · obtain ⟨a, c, hArc, hEq⟩ :=
      pathBottleneckRat_attained K start tail hne
    refine Or.inr (Or.inr ⟨a, c, hArc, ?_⟩)
    rw [min_eq_right hs, min_eq_right ht]
    exact hEq

end RationalPathMove
end FairDivision.FE.Hardness
