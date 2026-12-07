import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRecoveryFormulas
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedCodeNumeric
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Physical order of the manuscript's projected source mass

For one source buyer-good pair, terms are ordered by good copy, then
original-buyer copies and interpolation buyers. Flattening these two
indices gives one counted loop; the sum is exactly the two finite sums
in the manuscript, divided by the copy count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ProjectionTermOrder

open Lax109476Proofs.RationalArithmeticBounds

abbrev rows (k T : ℕ) : ℕ := k + (2 * T - 1)
abbrev count (k T : ℕ) : ℕ := k * rows k T

/-- The two source-buyer populations contributing to one projected entry. -/
def agent {n k T : ℕ} (i : Fin n) (a : Fin (rows k T)) :
    Fin (expandedAgentCount n k T) :=
  if h : a.val < k then
    expandedAgentCode n k T (.inl (.inl (i, ⟨a.val, h⟩)))
  else
    expandedAgentCode n k T
      (.inr (i, ⟨a.val - k, by have := a.isLt; dsimp [rows] at *; omega⟩))

/-- Good copy first, contributing buyer second. -/
def term {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (t : Fin (count k T)) : ℚ :=
  let ca := finProdFinEquiv.symm t
  x (agent i ca.2) (expandedGoodCode n k T d (.inl (.inl (g, ca.1))))

/-- The numeric buyer address has precisely the manuscript's original
and interpolation population offsets. -/
theorem agent_val {n k T : ℕ} (i : Fin n) (a : Fin (rows k T)) :
    (agent i a).val =
      if a.val < k then k * i.val + a.val
      else 2 * n * k + (2 * T - 1) * i.val + (a.val - k) := by
  unfold agent
  split_ifs with h
  · simp [expandedAgentCode_original_val]
  · simp [expandedAgentCode_interpolation_val]

/-- The flattened term order preserves both finite sums exactly. -/
theorem sum_term {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) :
    (∑ t : Fin (count k T), term (d := d) x i g t) =
      ∑ c : Fin k,
        ((∑ a : Fin k,
          x (expandedAgentCode n k T (.inl (.inl (i, a))))
            (expandedGoodCode n k T d (.inl (.inl (g, c))))) +
         (∑ a : Fin (2 * T - 1),
          x (expandedAgentCode n k T (.inr (i, a)))
            (expandedGoodCode n k T d (.inl (.inl (g, c)))))) := by
  rw [← Equiv.sum_comp (finProdFinEquiv :
    Fin k × Fin (rows k T) ≃ Fin (count k T))
    (term (d := d) x i g)]
  simp only [Fintype.sum_prod_type, term, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    simp [agent, a.isLt]
  · apply Finset.sum_congr rfl
    intro a _
    simp [agent, Nat.not_lt.mpr (Nat.le_add_right k a.val)]

/-- The physical sum followed by one rational division is the paper's
projected source allocation entry. -/
theorem projected_eq_sum_terms {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) :
    expandedProjectedSourceMassRat (d := d) x i g =
      (∑ t : Fin (count k T), term (d := d) x i g t) / (k : ℚ) := by
  rw [sum_term]
  rfl

/-- A total natural-indexed reading function for prefix-sum invariants. -/
def «at» {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (t : ℕ) : ℚ :=
  if h : t < count k T then term (d := d) x i g ⟨t, h⟩ else 0

def «prefix» {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (k₀ : ℕ) : ℚ :=
  ∑ t ∈ Finset.range k₀, «at» (d := d) x i g t

@[simp] theorem prefix_zero {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) : «prefix» (d := d) x i g 0 = 0 := by simp [«prefix»]

theorem prefix_succ {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (t : Fin (count k T)) :
    «prefix» (d := d) x i g (t.val + 1) =
      «prefix» (d := d) x i g t.val + term (d := d) x i g t := by
  simp [«prefix», Finset.sum_range_succ, «at», t.isLt]

theorem prefix_done {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) :
    «prefix» (d := d) x i g (count k T) =
      ∑ t : Fin (count k T), term (d := d) x i g t := by
  simpa [«prefix», «at»] using
    (Fin.sum_univ_eq_sum_range (n := count k T) («at» (d := d) x i g)).symm

/-- Sum heights use the imported exact rational finite-sum bound. -/
theorem prefix_height {n k T d H : ℕ}
    (x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ)
    (i g : Fin n) (hH : 1 ≤ H)
    (hx : ∀ a j, Height (x a j) H)
    (t : ℕ) (ht : t ≤ count k T) :
    Height («prefix» (d := d) x i g t) ((2 * H) ^ count k T) := by
  have hEach (j : ℕ) : Height («at» (d := d) x i g j) H := by
    unfold «at»
    split_ifs with h
    · exact hx _ _
    · exact height_mono _ height_zero hH
  have hSum := height_sum (Finset.range t) («at» (d := d) x i g)
    H (fun j _ => hEach j)
  apply height_mono _ (by simpa [«prefix»] using hSum)
  exact Nat.pow_le_pow_right (by omega) ht

end ProjectionTermOrder
end FairDivision.FE.Hardness
