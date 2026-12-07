import FairDivision.Markets.Matching.DivisibleSupportedFace
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fintype.EquivFin

/-!
# The no-dummy slot matrix for an exactly divisible fractional allocation

When `n ∣ m`, each agent has `m/n` slots. Dividing each of her item fractions
uniformly among these slots gives a square doubly stochastic matrix. For
`m = 0`, both row and column types are empty, so the same definitions apply.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Matrix

/-- The paper's `m/n` slots for each agent, without dummy slots. -/
abbrev DivisibleSlot (n m : ℕ) : Type := Fin n × Fin (m / n)

/-- Reindex the `m` items by the `n·(m/n)` slots. -/
noncomputable def divisibleItemSlotEquiv {n m : ℕ} (hdiv : n ∣ m) :
    Fin m ≃ DivisibleSlot n m :=
  Fintype.equivOfCardEq (by
    simp only [DivisibleSlot, Fintype.card_fin, Fintype.card_prod]
    exact (Nat.mul_div_cancel' hdiv).symm)

/-- If there is a real item and `n∣m`, the number of slots per agent is
positive. -/
theorem divisibleQuota_pos {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hdiv : n ∣ m) : 0 < m / n := by
  have heq : m = n * (m / n) := (Nat.mul_div_cancel' hdiv).symm
  by_contra hq
  have hz : m / n = 0 := Nat.eq_zero_of_not_pos hq
  simp [hz] at heq
  omega

/-- Uniformly split each fractional agent row over its `m/n` slots. -/
noncomputable def divisibleSlotMatrix {n m : ℕ} (hdiv : n ∣ m)
    (x : Fin n → Fin m → ℝ) :
    Matrix (DivisibleSlot n m) (DivisibleSlot n m) ℝ :=
  fun s t => x s.1 ((divisibleItemSlotEquiv hdiv).symm t) /
    ((m / n : ℕ) : ℝ)

/-- The no-dummy slot matrix is doubly stochastic. -/
theorem divisibleSlotMatrix_mem_doublyStochastic {n m : ℕ}
    (hn : 0 < n) (hdiv : n ∣ m)
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x) :
    divisibleSlotMatrix hdiv x ∈
      doublyStochastic ℝ (DivisibleSlot n m) := by
  classical
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    exact div_nonneg (hx.1 s.1 ((divisibleItemSlotEquiv hdiv).symm t))
      (Nat.cast_nonneg _)
  · intro s
    obtain ⟨i, k⟩ := s
    have hq : (0 : ℝ) < ((m / n : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)
    change (∑ t : DivisibleSlot n m,
      x i ((divisibleItemSlotEquiv hdiv).symm t) /
        ((m / n : ℕ) : ℝ)) = 1
    rw [← Finset.sum_div]
    rw [Equiv.sum_comp (divisibleItemSlotEquiv hdiv).symm]
    rw [hx.2.2 i, ← Nat.cast_div_charZero hdiv]
    exact div_self (ne_of_gt hq)
  · intro t
    let g : Fin m := (divisibleItemSlotEquiv hdiv).symm t
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le g.val) g.isLt
    have hq : (0 : ℝ) < ((m / n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (divisibleQuota_pos hn hm hdiv)
    have hq0 : ((m / n : ℕ) : ℝ) ≠ 0 := ne_of_gt hq
    change (∑ s : DivisibleSlot n m,
      x s.1 g / ((m / n : ℕ) : ℝ)) = 1
    rw [Fintype.sum_prod_type]
    have hslot (i : Fin n) :
        (∑ k : Fin (m / n), x i g / ((m / n : ℕ) : ℝ)) = x i g := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hq0]
    simp_rw [hslot]
    exact hx.2.1 g

/-- Mathlib Birkhoff decomposes the exact slot matrix into a finite
probability distribution on perfect matchings. -/
theorem exists_divisible_slot_perm_decomposition {n m : ℕ}
    (hn : 0 < n) (hdiv : n ∣ m)
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x) :
    ∃ w : Equiv.Perm (DivisibleSlot n m) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧
      (∑ σ, w σ) = 1 ∧
      (∑ σ, w σ • σ.permMatrix ℝ) = divisibleSlotMatrix hdiv x := by
  exact exists_eq_sum_perm_of_mem_doublyStochastic
    (divisibleSlotMatrix_mem_doublyStochastic hn hdiv x hx)

end FairDivision.FE
