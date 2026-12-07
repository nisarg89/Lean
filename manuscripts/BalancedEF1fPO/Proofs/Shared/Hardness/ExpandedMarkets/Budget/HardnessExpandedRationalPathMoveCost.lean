import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalSimplePath
import FairDivision.Finite.ExactFairness.SupportedTransportationPathMove
import Mathlib.Tactic

/-!
# Entrywise cost of the explicit rational path move

The finite transportation argument bounds each column transfer by two
units of entrywise distance per unit moved. This is the same accounting
for the explicit rational operation used by the answer decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- The entrywise real distance of one rational column transfer. -/
theorem moveToDiagonalRat_l1_le {n : ℕ}
    (K : Fin n → Fin n → ℚ) (i j : Fin n) (δ : ℚ)
    (hδ : 0 ≤ δ) :
    (∑ a : Fin n, ∑ b : Fin n,
      |(moveToDiagonalRat K i j δ a b : ℝ) - (K a b : ℝ)|) ≤
        2 * (δ : ℝ) := by
  have hreal : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  convert moveToDiagonal_l1_le
    (fun a b => (K a b : ℝ)) i j (δ : ℝ) hreal using 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [moveToDiagonalRat_cast]

/-- The explicit rational path transfer pays at most twice its arc
count times the transferred amount in entrywise real distance. -/
theorem moveAlongSimplePathRat_l1_le {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) (tail : List (Fin n)) (δ : ℚ)
    (hδ : 0 ≤ δ) :
    (∑ a : Fin n, ∑ b : Fin n,
      |(moveAlongSimplePathRat K start tail δ a b : ℝ) -
        (K a b : ℝ)|) ≤
      2 * tail.length * (δ : ℝ) := by
  induction tail generalizing K start with
  | nil => simp [moveAlongSimplePathRat]
  | cons next rest ih =>
      let Y := moveAlongSimplePathRat K next rest δ
      let Z := moveToDiagonalRat Y start next δ
      have hstep :
          (∑ a : Fin n, ∑ b : Fin n,
            |(Z a b : ℝ) - (Y a b : ℝ)|) ≤
            2 * (δ : ℝ) := by
        exact moveToDiagonalRat_l1_le Y start next δ hδ
      have htail :
          (∑ a : Fin n, ∑ b : Fin n,
            |(Y a b : ℝ) - (K a b : ℝ)|) ≤
            2 * rest.length * (δ : ℝ) :=
        ih K next
      have htri := matrixL1_triangle
        (fun a b => (Z a b : ℝ))
        (fun a b => (Y a b : ℝ))
        (fun a b => (K a b : ℝ))
      change (∑ a : Fin n, ∑ b : Fin n,
          |(Z a b : ℝ) - (K a b : ℝ)|) ≤
        2 * (next :: rest).length * (δ : ℝ)
      have htotal := htri.trans (add_le_add hstep htail)
      simpa [List.length_cons, Z, Y, moveAlongSimplePathRat] using
        (show (∑ a : Fin n, ∑ b : Fin n,
            |(Z a b : ℝ) - (K a b : ℝ)|) ≤
          2 * (rest.length + 1) * (δ : ℝ) by
            nlinarith [htotal])

end RationalPathMove
end FairDivision.FE.Hardness
