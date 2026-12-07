import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationStep

/-!
# Summing spending comparisons along one interpolation stage

This gives the quantitative path estimate behind the manuscript's
`αmax * (1/T + 3*T*e)` term. The remaining source-market proof supplies
the stage's envy inequalities and the bound on accumulated slack.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A finite path's spending variation is controlled by one-step bounds,
the positive variation of the changed valuation mass, and the slacks. -/
theorem interpolation_spending_stage_le
    (b q s : ℕ → ℝ) (T : ℕ) (e h K αmax S : ℝ)
    (hh : 0 ≤ h) (hα : 0 ≤ αmax)
    (hK : 0 ≤ K) (hq0 : 0 ≤ q 0) (hqT : q T ≤ 1)
    (hdown : ∀ t < T, -K ≤ q (t + 1) - q t)
    (hstep : ∀ t < T,
      |b (t + 1) - b t| ≤
        αmax * (e + h * max (q (t + 1) - q t) 0) +
        s t + s (t + 1))
    (hslacks :
      (∑ t ∈ Finset.range T, (s t + s (t + 1))) ≤ 2 * S) :
    |b T - b 0| ≤
      αmax * ((T : ℝ) * e + h * (1 + (T : ℝ) * K)) + 2 * S := by
  let cap : ℕ → ℝ := fun t =>
    αmax * (e + h * max (q (t + 1) - q t) 0) + s t + s (t + 1)
  have hvar := interpolation_positive_variation_le q T K hK hq0 hqT hdown
  have htel : ∀ n : ℕ,
      (∑ t ∈ Finset.range n, (b (t + 1) - b t)) = b n - b 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hcap :
      (∑ t ∈ Finset.range T, cap t) =
        αmax * ((T : ℝ) * e +
          h * (∑ t ∈ Finset.range T, max (q (t + 1) - q t) 0)) +
        (∑ t ∈ Finset.range T, (s t + s (t + 1))) := by
    unfold cap
    simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    simp
    ring
  have hvarscaled :
      αmax * ((T : ℝ) * e +
        h * (∑ t ∈ Finset.range T, max (q (t + 1) - q t) 0)) ≤
      αmax * ((T : ℝ) * e + h * (1 + (T : ℝ) * K)) := by
    apply mul_le_mul_of_nonneg_left _ hα
    have hscaled := mul_le_mul_of_nonneg_left hvar hh
    linarith
  have hcapBound :
      (∑ t ∈ Finset.range T, cap t) ≤
        αmax * ((T : ℝ) * e + h * (1 + (T : ℝ) * K)) + 2 * S := by
    rw [hcap]
    linarith
  have hupper : b T - b 0 ≤ ∑ t ∈ Finset.range T, cap t := by
    rw [← htel T]
    apply Finset.sum_le_sum
    intro t ht
    exact (le_abs_self _).trans (hstep t (Finset.mem_range.mp ht))
  have hlower : -(b T - b 0) ≤ ∑ t ∈ Finset.range T, cap t := by
    rw [← htel T, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have h := (abs_le.mp (hstep t (Finset.mem_range.mp ht))).1
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end FairDivision.FE.Hardness
