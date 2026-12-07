import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalPathCapacityFacts
import Mathlib.Tactic

/-!
# Rational one-arc supported transportation

The supported row correction can be carried out over rational matrices.
This module proves the elementary transfer guards directly in `ℚ` so
a later finite iteration can serialize its output without a real-to-
rational choice principle.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalPathMove

/-- Rational unit-column feasibility. -/
def IsColumnStochasticRat {n : ℕ}
    (K : Fin n → Fin n → ℚ) : Prop :=
  (∀ i g, 0 ≤ K i g) ∧
    (∀ g, (∑ i : Fin n, K i g) = 1)

/-- Support in a finite allowed bipartite relation. -/
def SupportedOnRat {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (K : Fin n → Fin n → ℚ) : Prop :=
  ∀ i g, K i g ≠ 0 → E i g

/-- Rational one-arc transfer preserves nonnegative entries. -/
theorem moveToDiagonalRat_nonneg {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ)
    (hij : i ≠ j)
    (hK : ∀ a b, 0 ≤ K a b)
    (hδ : 0 ≤ δ) (hcap : δ ≤ K i j) :
    ∀ a b, 0 ≤ moveToDiagonalRat K i j δ a b := by
  intro a b
  by_cases hsource : a = i ∧ b = j
  · rcases hsource with ⟨ha, hb⟩
    subst a
    subst b
    simp [moveToDiagonalRat, hij]
    linarith
  · by_cases htarget : a = j ∧ b = j
    · rcases htarget with ⟨ha, hb⟩
      subst a
      subst b
      have hji : j ≠ i := Ne.symm hij
      simp [moveToDiagonalRat, hji]
      linarith [hK j j]
    · simp [moveToDiagonalRat, hsource, htarget]
      exact hK a b

/-- The update keeps every rational column at unit supply. -/
theorem moveToDiagonalRat_columnStochastic {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ)
    (hij : i ≠ j)
    (hK : IsColumnStochasticRat K)
    (hδ : 0 ≤ δ) (hcap : δ ≤ K i j) :
    IsColumnStochasticRat
      (moveToDiagonalRat K i j δ) := by
  refine ⟨moveToDiagonalRat_nonneg
    K i j δ hij hK.1 hδ hcap, ?_⟩
  intro g
  rw [moveToDiagonalRat_columnSum]
  exact hK.2 g

/-- The only possibly new support edge is the permitted diagonal. -/
theorem moveToDiagonalRat_supported {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ)
    (hK : SupportedOnRat E K)
    (hdiag : E j j)
    (hδ : 0 ≤ δ) (hcap : δ ≤ K i j)
    (a b : Fin n)
    (hnew : moveToDiagonalRat K i j δ a b ≠ 0) :
    E a b := by
  by_cases htarget : a = j ∧ b = j
  · rcases htarget with ⟨ha, hb⟩
    subst a
    subst b
    exact hdiag
  · by_cases hsource : a = i ∧ b = j
    · rcases hsource with ⟨ha, hb⟩
      subst a
      subst b
      by_cases hold : K i j = 0
      · have hδzero : δ = 0 := by
          have hle : δ ≤ 0 := by simpa [hold] using hcap
          exact le_antisymm hle hδ
        exfalso
        simp [moveToDiagonalRat, htarget, hold, hδzero] at hnew
      · exact hK i j hold
    · have heq : moveToDiagonalRat K i j δ a b = K a b := by
        simp [moveToDiagonalRat, htarget, hsource]
      exact hK a b (by simpa [heq] using hnew)

/-- Exact source-row change under a one-arc rational move. -/
theorem moveToDiagonalRat_sourceRow {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ) (hij : i ≠ j) :
    (∑ g : Fin n, moveToDiagonalRat K i j δ i g) =
      (∑ g : Fin n, K i g) - δ := by
  classical
  simp [moveToDiagonalRat, hij,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Exact destination-row change. -/
theorem moveToDiagonalRat_targetRow {n : ℕ}
    (K : Fin n → Fin n → ℚ)
    (i j : Fin n) (δ : ℚ) (hij : i ≠ j) :
    (∑ g : Fin n, moveToDiagonalRat K i j δ j g) =
      (∑ g : Fin n, K j g) + δ := by
  classical
  have hji : j ≠ i := Ne.symm hij
  simp [moveToDiagonalRat, hji,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

end RationalPathMove
end FairDivision.FE.Hardness
