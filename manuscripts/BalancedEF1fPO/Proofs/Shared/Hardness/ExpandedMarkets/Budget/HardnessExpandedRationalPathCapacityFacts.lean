import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathCapacity
import Mathlib.Tactic

/-!
# Positive rational path transfer and capacity bounds

These are the executable counterparts of the real path-bottleneck
facts used by the FE supported transportation correction. They state
exactly the guards needed by a rational path move.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- Positive rational arc entries give a positive rational bottleneck. -/
theorem pathBottleneckRat_pos {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) (tail : List (Fin n))
    (hchain : List.IsChain (fun i j => 0 < K i j)
      (start :: tail)) (hne : tail ≠ []) :
    0 < pathBottleneckRat K start tail := by
  have hreal : List.IsChain
      (PositiveArc (fun i g => (K i g : ℝ)))
      (start :: tail) := by
    apply hchain.imp
    intro i j hij
    change (0 : ℝ) < (K i j : ℝ)
    exact_mod_cast hij
  have hp := pathBottleneck_pos
    (fun i g => (K i g : ℝ)) start tail hreal hne
  rw [← pathBottleneckRat_cast] at hp
  exact_mod_cast hp

/-- The rational bottleneck fits every arc of the path. -/
theorem pathBottleneckRat_le_chain {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) (tail : List (Fin n))
    (hne : tail ≠ []) :
    List.IsChain
      (fun i j => pathBottleneckRat K start tail ≤ K i j)
      (start :: tail) := by
  have hreal := pathBottleneck_le_chain
    (fun i g => (K i g : ℝ)) start tail hne
  apply hreal.imp
  intro i j hij
  rw [← pathBottleneckRat_cast] at hij
  exact_mod_cast hij

/-- The canonical amount is positive at a surplus-to-deficit path. -/
theorem criticalPathAmountRat_pos {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n))
    (hchain : List.IsChain (fun i j => 0 < K i j)
      (start :: tail)) (hne : tail ≠ [])
    (hsurplus : 1 < ∑ g : Fin n, K start g)
    (hdeficit : (∑ g : Fin n, K sink g) < 1) :
    0 < criticalPathAmountRat K start sink tail := by
  have hsource : (0 : ℚ) <
      (∑ g : Fin n, K start g) - 1 := by linarith
  have hsink : (0 : ℚ) <
      1 - ∑ g : Fin n, K sink g := by linarith
  exact lt_min hsource
    (lt_min hsink
      (pathBottleneckRat_pos K start tail hchain hne))

/-- The move fits both endpoint imbalances. -/
theorem criticalPathAmountRat_endpoint_bounds {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n)) :
    criticalPathAmountRat K start sink tail ≤
      (∑ g : Fin n, K start g) - 1 ∧
    criticalPathAmountRat K start sink tail ≤
      1 - ∑ g : Fin n, K sink g := by
  unfold criticalPathAmountRat
  exact ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _)⟩

/-- The same amount fits each positive path entry. -/
theorem criticalPathAmountRat_le_chain {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n))
    (hne : tail ≠ []) :
    List.IsChain
      (fun i j =>
        criticalPathAmountRat K start sink tail ≤ K i j)
      (start :: tail) := by
  have hcap := pathBottleneckRat_le_chain K start tail hne
  apply hcap.imp
  intro i j hij
  exact ((min_le_right _ _).trans
    (min_le_right _ _)).trans hij

end RationalPathMove
end FairDivision.FE.Hardness
