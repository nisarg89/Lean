import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCounts

/-!
# Exact rational supply of universally desirable goods

The original declaration/proof is moved once from ExpandedPopulations so
both historical and current single-stage markets use the same division
identity. Its public name and statement are unchanged.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Divisibility of `k` by the reciprocal denominator makes the
universal-good count exactly `θkn` for `θ=1/d`. -/
theorem universalGoodCount_ratio (n k d : ℕ)
    (hd : 0 < d) (hdiv : d ∣ k) :
    (universalGoodCount n k d : ℝ) =
      (n * k : ℝ) / d := by
  obtain ⟨m, hm⟩ := hdiv
  have hdiv' : d ∣ k * n := by
    refine ⟨m * n, ?_⟩
    rw [hm]
    ring
  have hnat : universalGoodCount n k d * d = k * n := by
    unfold universalGoodCount
    exact Nat.div_mul_cancel hdiv'
  have hreal :
      (universalGoodCount n k d : ℝ) * d = (k : ℝ) * n := by
    exact_mod_cast hnat
  have hdr : (d : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hd
  apply (eq_div_iff hdr).2
  nlinarith [hreal]

end FairDivision.FE.Hardness
