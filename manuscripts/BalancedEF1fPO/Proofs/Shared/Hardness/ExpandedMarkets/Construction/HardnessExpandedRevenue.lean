import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessUniversalRevenue
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedColumns

/-!
# Universal-good revenue in the explicit expanded market

For the manuscript's choice `θ = 1/d`, `d ∣ k`, and `2T ≤ k`,
the market contains exactly `θkn` universally desirable goods and
at most `3kn` agents. Their common price is therefore at most three
times the maximum agent spending after multiplication by `θ`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The revenue half of the manuscript's welfare-weight bound, using
the actual finite expanded market rather than abstract populations. -/
theorem expandedUniversal_revenue_le_maxSpending {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 2 * T ≤ k)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ g, 0 ≤ p g)
    (P bmax : ℝ)
    (hP : ∀ g ∈ expandedUniversalSet n k T d, p g = P)
    (hbmax : ∀ i, matchingSpending p x i ≤ bmax) :
    (1 / (d : ℝ)) * P ≤ 3 * bmax := by
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hbnonneg : 0 ≤ bmax := by
    let i : Fin (expandedAgentCount n k T) := ⟨0, hA⟩
    exact le_trans (matchingSpending_nonneg p x hp hx i) (hbmax i)
  have hrev := uniformGood_revenue_le_maxSpending x p hx hp
    (expandedUniversalSet n k T d) P bmax hP hbmax
  have hcount : ((expandedUniversalSet n k T d).card : ℝ) =
      (n * k : ℝ) / d := by
    rw [expandedUniversalSet_card, universalGoodCount_ratio n k d hd hdiv]
  have hAreal : (expandedAgentCount n k T : ℝ) ≤
      3 * (n * k : ℝ) := by
    have hnat := expandedAgentCount_le_three_copies n k T hT
    have hreal : (expandedAgentCount n k T : ℝ) ≤
        (3 * k * n : ℝ) := by exact_mod_cast hnat
    push_cast at hreal ⊢
    nlinarith
  have hR : (0 : ℝ) < (n * k : ℝ) := by
    exact_mod_cast Nat.mul_pos hn hk
  have hrev' : ((n * k : ℝ) / d) * P ≤
      (3 * (n * k : ℝ)) * bmax := by
    rw [← hcount]
    exact le_trans hrev (mul_le_mul_of_nonneg_right hAreal hbnonneg)
  have hscaled : (n * k : ℝ) * ((1 / (d : ℝ)) * P) ≤
      (n * k : ℝ) * (3 * bmax) := by
    calc
      (n * k : ℝ) * ((1 / (d : ℝ)) * P) =
          ((n * k : ℝ) / d) * P := by ring
      _ ≤ (3 * (n * k : ℝ)) * bmax := hrev'
      _ = (n * k : ℝ) * (3 * bmax) := by ring
  exact (mul_le_mul_iff_of_pos_left hR).mp hscaled

end FairDivision.FE.Hardness
