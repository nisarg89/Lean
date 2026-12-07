import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyProjectionCore

/-!
# The shared copied-good expenditure proof

The original source-cost and weighted projection proofs, with arbitrary
interior population L and the actual good codec supplied by either facade.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CopyProjection

/-- Copied source expenditure is bounded by the full nonnegative row cost. -/
theorem originalCost_le_full {n k U Z A : ℕ}
    (code : (((Fin n × Fin k) ⊕ Fin U) ⊕ Fin Z) ≃ Fin A)
    (row p : Fin A → ℝ) (q : Fin n → ℝ)
    (hRow : ∀ g, 0 ≤ row g) (hp : ∀ g, 0 ≤ p g)
    (hq : ∀ g c, q g ≤ p (code (.inl (.inl (g, c))))) :
    (∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c)))) * q g) ≤
      ∑ h : Fin A, row h * p h := by
  have hCopy :
      (∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c)))) * q g) ≤
      ∑ g : Fin n, ∑ c : Fin k,
        row (code (.inl (.inl (g, c)))) * p (code (.inl (.inl (g, c)))) := by
    apply Finset.sum_le_sum
    intro g _
    apply Finset.sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_left (hq g c) (hRow _)
  have hFull : (∑ h : Fin A, row h * p h) =
      (∑ g : Fin n, ∑ c : Fin k,
        row (code (.inl (.inl (g, c)))) * p (code (.inl (.inl (g, c))))) +
      (∑ h : Fin U,
        row (code (.inl (.inr h))) * p (code (.inl (.inr h)))) +
      (∑ h : Fin Z, row (code (.inr h)) * p (code (.inr h))) := by
    rw [← Equiv.sum_comp code]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hU : 0 ≤ ∑ h : Fin U, row (code (.inl (.inr h))) * p (code (.inl (.inr h))) :=
    Finset.sum_nonneg (fun h _ => mul_nonneg (hRow _) (hp _))
  have hZ : 0 ≤ ∑ h : Fin Z, row (code (.inr h)) * p (code (.inr h)) :=
    Finset.sum_nonneg (fun h _ => mul_nonneg (hRow _) (hp _))
  linarith

/-- A unit row contributes at most the source-price cap. -/
theorem originalCost_le_cap {n k U Z A : ℕ}
    (code : (((Fin n × Fin k) ⊕ Fin U) ⊕ Fin Z) ≃ Fin A)
    (row : Fin A → ℝ) (q : Fin n → ℝ) (M : ℝ)
    (hRow : ∀ g, 0 ≤ row g) (hMass : (∑ g, row g) = 1)
    (hq : ∀ g, q g ≤ M) (hM : 0 ≤ M) :
    (∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c)))) * q g) ≤ M := by
  have hWeighted :
      (∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c)))) * q g) ≤
        M * (∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c)))) ) := by
    calc
      _ ≤ ∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c)))) * M := by
        apply Finset.sum_le_sum
        intro g _
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_left (hq g) (hRow _)
      _ = _ := by simp only [Finset.mul_sum, mul_comm]
  have hBound := mul_le_mul_of_nonneg_left
    (originalGood_row_le_one code row hRow hMass) hM
  linarith

/-- The same average expenditure proof at the exact interior count L. -/
theorem projected_price_le {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ)
    (q : Fin n → ℝ) (M : ℝ) (i : Fin n) (hk : 0 < k)
    (hOriginal : ∀ a : Fin k, (∑ g : Fin n, ∑ c : Fin k, q g * original i a g c) ≤ 1)
    (hInterior : ∀ t : Fin L, (∑ g : Fin n, ∑ c : Fin k, q g * interior i t g c) ≤ M) :
    (∑ g, q g * projected original interior i g) ≤
      ((k : ℝ) + (L : ℝ) * M) / (k : ℝ) := by
  have hO : (∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k, q g * original i a g c) ≤ (k : ℝ) := by
    calc
      _ ≤ ∑ _a : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun a _ => hOriginal a)
      _ = _ := by simp
  have hI : (∑ t : Fin L, ∑ g : Fin n, ∑ c : Fin k, q g * interior i t g c) ≤ (L : ℝ) * M := by
    calc
      _ ≤ ∑ _t : Fin L, M := Finset.sum_le_sum (fun t _ => hInterior t)
      _ = _ := by simp
  rw [projected_weighted_eq]
  exact div_le_div_of_nonneg_right (add_le_add hO hI) (Nat.cast_nonneg _)

end FairDivision.FE.Hardness.CopyProjection
