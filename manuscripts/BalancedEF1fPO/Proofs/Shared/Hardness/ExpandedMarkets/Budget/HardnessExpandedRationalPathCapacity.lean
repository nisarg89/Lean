import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathMove
import FairDivision.Finite.ExactFairness.SupportedTransportationBottleneck
import Mathlib.Tactic

/-!
# Rational critical amount for a supported row path

The finite FE correction uses the minimum of the endpoint imbalance
and the positive entries on a path. This minimum stays rational when
the allocation is rational; its real cast is the exact amount used by
the existing path-progress proof.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- Minimum entry along a nonempty rational row path. -/
def pathBottleneckRat {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) : List (Fin n) → ℚ
  | [] => 0
  | [next] => K start next
  | next :: following :: rest =>
      min (K start next)
        (pathBottleneckRat K next (following :: rest))

/-- Rational path bottlenecks agree with the real construction. -/
theorem pathBottleneckRat_cast {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) (tail : List (Fin n)) :
    (pathBottleneckRat K start tail : ℝ) =
      pathBottleneck (fun i g => (K i g : ℝ))
        start tail := by
  induction tail generalizing start with
  | nil => simp [pathBottleneckRat, pathBottleneck]
  | cons next rest ih =>
      cases rest with
      | nil => simp [pathBottleneckRat, pathBottleneck]
      | cons following rest =>
          simp only [pathBottleneckRat,
            pathBottleneck, Rat.cast_min]
          rw [ih next]

/-- Endpoint and path capacities choose one exact rational move. -/
def criticalPathAmountRat {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n)) : ℚ :=
  min ((∑ g : Fin n, K start g) - 1)
    (min (1 - ∑ g : Fin n, K sink g)
      (pathBottleneckRat K start tail))

/-- The selected rational amount casts to the identical real
endpoint/path minimum. -/
theorem criticalPathAmountRat_cast {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start sink : Fin n) (tail : List (Fin n)) :
    (criticalPathAmountRat K start sink tail : ℝ) =
      min ((rowMass (fun i g => (K i g : ℝ)) start) - 1)
        (min (1 - rowMass
          (fun i g => (K i g : ℝ)) sink)
          (pathBottleneck
            (fun i g => (K i g : ℝ)) start tail)) := by
  simp [criticalPathAmountRat, rowMass,
    Rat.cast_min, Rat.cast_sum,
    pathBottleneckRat_cast]

end RationalPathMove
end FairDivision.FE.Hardness
