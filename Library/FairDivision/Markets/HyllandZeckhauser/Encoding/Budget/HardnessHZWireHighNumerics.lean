import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Quantitative high spending of an incoming wire buyer

For the manuscript's wire row, high goods have value one, source low goods
have value one half, and all other goods have value zero. The two benchmark
branches are stated as the exact linear inequalities obtained from a
feasible low-only or mixed bundle and approximate best response. They yield
a per-buyer high-spending bound without dividing by an unbounded high price.
The market-specific benchmark construction and group-sum transport are
separate source modules.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A low good costing at least one gives a fractional low-only benchmark.
The wire buyer's high expenditure is then at most `99ε` whenever the high
price is at least `7/2` and the low price at most `11/10`. -/
theorem hzWireHighSpend_le_of_lowDear
    (ε p q H L : ℝ)
    (hε : 0 ≤ ε) (hp : 7 / 2 ≤ p)
    (hqlo : 1 ≤ q) (hqhi : q ≤ 11 / 10)
    (hH : 0 ≤ H)
    (hbudget : p * H + q * L ≤ 1 + ε)
    (hbenchmark : 1 ≤ 2 * q * H + q * L + 2 * q * ε) :
    p * H ≤ 99 * ε := by
  have hp3q : 3 * q ≤ p := by linarith
  have hratio : p ≤ 3 * (p - 2 * q) := by linarith
  have hkey : (p - 2 * q) * H ≤ (1 + 2 * q) * ε := by
    nlinarith [hbudget, hbenchmark]
  have hscaled : p * H ≤ 3 * (p - 2 * q) * H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio) hH]
  have hqε : q * ε ≤ (11 / 10) * ε :=
    mul_le_mul_of_nonneg_right hqhi hε
  nlinarith [hscaled, hkey, hqε]

/-- A low good costing below one admits the mixed unit-mass/unit-budget
benchmark with high fraction `t`, where `(p-q)t=1-q`. The source low-price
floor is represented by `1-δ-59ε≤q`. -/
theorem hzWireHighSpend_le_of_lowCheap
    (ε p q δ H L t : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hp : 7 / 2 ≤ p)
    (hqlo : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - δ - 59 * ε ≤ q)
    (hH : 0 ≤ H) (ht : 0 ≤ t)
    (hmix : (p - q) * t = 1 - q)
    (hbudget : p * H + q * L ≤ 1 + ε)
    (hbenchmark : 1 + t ≤ 2 * H + L + 2 * ε) :
    p * H ≤ (3 / 2) * δ + 99 * ε := by
  have hp3q : 3 * q ≤ p := by linarith
  have hratio1 : p ≤ (3 / 2) * (p - q) := by linarith
  have hratio2 : p ≤ 3 * (p - 2 * q) := by linarith
  have hbenchmarkQ := mul_le_mul_of_nonneg_left hbenchmark hqlo
  have hkey : (p - 2 * q) * (H - t) ≤ (1 + 2 * q) * ε := by
    nlinarith [hbudget, hbenchmarkQ, hmix]
  have hpt : p * t ≤ (3 / 2) * (1 - q) := by
    have h := mul_le_mul_of_nonneg_right hratio1 ht
    nlinarith [h, hmix]
  have hqε : q * ε ≤ (11 / 10) * ε :=
    mul_le_mul_of_nonneg_right hqhi hε
  by_cases hHt : H ≤ t
  · have hp0 : 0 ≤ p := by linarith
    have h := mul_le_mul_of_nonneg_left hHt hp0
    nlinarith [h, hpt, hqε]
  · have hHt0 : 0 ≤ H - t := by linarith
    have h := mul_le_mul_of_nonneg_right hratio2 hHt0
    have hshift : p * (H - t) ≤ 3 * (1 + 2 * q) * ε := by
      nlinarith [h, hkey]
    nlinarith [hpt, hshift, hqε]

/-- Either low-price benchmark gives one uniform high-spending bound. The
`δ` term is the inverse market-scale offset in the source low-price floor. -/
theorem hzWireHighSpend_le_of_benchmarks
    (ε p q δ H L : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hp : 7 / 2 ≤ p)
    (hqlo : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hqlower : 1 - δ - 59 * ε ≤ q)
    (hH : 0 ≤ H)
    (hbudget : p * H + q * L ≤ 1 + ε)
    (hdear : 1 ≤ q →
      1 ≤ 2 * q * H + q * L + 2 * q * ε)
    (hcheap : q < 1 → ∃ t : ℝ,
      0 ≤ t ∧ (p - q) * t = 1 - q ∧
        1 + t ≤ 2 * H + L + 2 * ε) :
    p * H ≤ (3 / 2) * δ + 99 * ε := by
  by_cases hq : 1 ≤ q
  · have h := hzWireHighSpend_le_of_lowDear
      ε p q H L hε hp hq hqhi hH hbudget (hdear hq)
    nlinarith
  · obtain ⟨t, ht, hmix, hbench⟩ := hcheap (lt_of_not_ge hq)
    exact hzWireHighSpend_le_of_lowCheap
      ε p q δ H L t hε hδ hp hqlo hqhi hqlower
      hH ht hmix hbudget hbench

/-- With at most `24k` incoming wire buyers, the paper's inverse-scale
source low-price floor leaves a strict margin below nine in total high
spending. The explicit requirement `kε≤1/2000` is implied by the final
inverse-square accuracy hierarchy for `k≥28032`. -/
theorem hzIncomingWireHighSpend_le_nine {A : ℕ}
    (k ε δ : ℝ) (I : Finset (Fin A)) (e : Fin A → ℝ)
    (hk : 0 < k) (hε : 0 ≤ ε)
    (hδ : δ = 3 / (16 * k))
    (hcount : (I.card : ℝ) ≤ 24 * k)
    (hsmall : k * ε ≤ 1 / 2000)
    (hrow : ∀ i ∈ I, e i ≤ (3 / 2) * δ + 99 * ε) :
    (∑ i ∈ I, e i) ≤ 9 := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hbound0 : 0 ≤ (3 / 2) * δ + 99 * ε := by
    positivity
  have hsum : (∑ i ∈ I, e i) ≤
      (I.card : ℝ) * ((3 / 2) * δ + 99 * ε) := by
    calc
      (∑ i ∈ I, e i) ≤ ∑ _i ∈ I, ((3 / 2) * δ + 99 * ε) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hrow i hi
      _ = (I.card : ℝ) * ((3 / 2) * δ + 99 * ε) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
  have hcount' := mul_le_mul_of_nonneg_right hcount hbound0
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hkd : k * δ = 3 / 16 := by
    rw [hδ]
    field_simp [hk0]
  nlinarith [hsum, hcount', hsmall, hkd]

end FairDivision.FE.Hardness
