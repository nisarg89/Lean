import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalSelectedFillProperties
import FairDivision.Finite.ExactFairness.SupportedTransportationPathMove
import Mathlib.Tactic

/-!
# Rational supported-row path moves

The FE source completion's row correction transfers a critical rational
amount along a simple positive path. This file gives the exact finite
matrix update on rational data and identifies its real interpretation.
Path selection, critical-amount selection, and bounded iteration are
separate proof modules.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

open FairDivision.Finite

/-- Move `δ` mass within one rational column from row `i` to row `j`. -/
def moveToDiagonalRat {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ) (a b : Fin n) : ℚ :=
  K a b + (if a = j ∧ b = j then δ else 0) -
    (if a = i ∧ b = j then δ else 0)

/-- The rational one-arc update casts to the real update used by the
finite transportation proof. -/
theorem moveToDiagonalRat_cast {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ) (a b : Fin n) :
    (moveToDiagonalRat K i j δ a b : ℝ) =
      moveToDiagonal (fun c h => (K c h : ℝ)) i j
        (δ : ℝ) a b := by
  classical
  simp only [moveToDiagonalRat, moveToDiagonal, Rat.cast_add, Rat.cast_sub,
    apply_ite, Rat.cast_zero]
  split_ifs <;> rfl

/-- The one-arc update keeps every rational column total unchanged. -/
theorem moveToDiagonalRat_columnSum {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ) (b : Fin n) :
    (∑ a : Fin n, moveToDiagonalRat K i j δ a b) =
      ∑ a : Fin n, K a b := by
  classical
  by_cases hb : b = j
  · subst b
    simp [moveToDiagonalRat, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  · simp [moveToDiagonalRat, hb]

/-- A rational simple-path transfer, processed backwards so that each
column is touched only once. -/
def moveAlongSimplePathRat {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) (tail : List (Fin n))
    (δ : ℚ) : Fin n → Fin n → ℚ :=
  match tail with
  | [] => K
  | next :: rest =>
      moveToDiagonalRat
        (moveAlongSimplePathRat K next rest δ)
        start next δ

/-- The same explicit path fold on real matrices. -/
def moveAlongSimplePathReal {n : ℕ}
    (K : Fin n → Fin n → ℝ)
    (start : Fin n) (tail : List (Fin n))
    (δ : ℝ) : Fin n → Fin n → ℝ :=
  match tail with
  | [] => K
  | next :: rest =>
      moveToDiagonal
        (moveAlongSimplePathReal K next rest δ)
        start next δ

/-- Rational path transfer agrees entrywise with the real formula. -/
theorem moveAlongSimplePathRat_cast {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (start : Fin n) (tail : List (Fin n))
    (δ : ℚ) (a b : Fin n) :
    (moveAlongSimplePathRat K start tail δ a b : ℝ) =
      moveAlongSimplePathReal
        (fun c h => (K c h : ℝ)) start tail (δ : ℝ) a b := by
  induction tail generalizing start a b with
  | nil => rfl
  | cons next rest ih =>
      simp only [moveAlongSimplePathRat,
        moveAlongSimplePathReal]
      rw [moveToDiagonalRat_cast]
      congr 1
      funext c h
      exact ih (start := next) (a := c) (b := h)

end RationalPathMove
end FairDivision.FE.Hardness
