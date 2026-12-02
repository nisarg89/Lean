import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charged probe moments

`H` is the largest dyadic size reached, including the first blocked batch;
`N` is the analysis charge, including that batch's full nominal probe count.
Neither variable is required to respect the cap on *actual* queries. An
unreached cell contributes `H = N = 0`. The replay argument supplying the
size tail is separate from this moment calculation.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.ProbeMoments

open MeasureTheory Set
open scoped BigOperators ENNReal

def powerGeometric (q h : ℕ) : ℝ := ((h+1 : ℕ) : ℝ)^q / 2^(h+1)

theorem powerGeometric_summable (q : ℕ) : Summable (powerGeometric q) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one q (r := (2 : ℝ)⁻¹) (by norm_num)
  have hs := (summable_nat_add_iff 1).mpr h
  change Summable (fun n : ℕ => powerGeometric q n)
  simpa [powerGeometric, div_eq_mul_inv, inv_pow] using hs

private theorem powerGeometric_nonneg (q h : ℕ) : 0 ≤ powerGeometric q h := by
  unfold powerGeometric
  positivity

def momentFactor (q : ℕ) : ℝ := 16^q + 8^q * ∑' h : ℕ, powerGeometric q h

def probeConstant (q : ℕ) : ℝ := 32^q * momentFactor q

private theorem momentFactor_nonneg (q : ℕ) : 0 ≤ momentFactor q := by
  have hs : 0 ≤ ∑' h : ℕ, powerGeometric q h := tsum_nonneg (powerGeometric_nonneg q)
  unfold momentFactor
  positivity

private theorem tailTerm_eq (q n : ℕ) :
    (8 * ((n+1 : ℕ) : ℝ≥0∞))^q * (2 : ℝ≥0∞)⁻¹^(n+1) =
      ENNReal.ofReal (8^q * powerGeometric q n) := by
  have h₀ : (0 : ℝ) ≤ 8 := by norm_num
  have h₁ : (0 : ℝ) < 2^(n+1) := by positivity
  have h₂ : 0 ≤ ((n+1 : ℕ) : ℝ) := by positivity
  unfold powerGeometric
  rw [ENNReal.ofReal_mul (pow_nonneg h₀ _), ENNReal.ofReal_div_of_pos h₁,
    ENNReal.ofReal_pow h₀, ENNReal.ofReal_pow h₂, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  have hcast : ENNReal.ofReal ((n+1 : ℕ) : ℝ) = ((n+1 : ℕ) : ℝ≥0∞) := by
    simp only [ENNReal.ofReal_natCast]
  rw [hcast]
  simp [mul_pow, div_eq_mul_inv, ENNReal.inv_pow, mul_assoc]

private theorem tsum_scaled_powerGeometric (q : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal (8^q * powerGeometric q n)) =
      ENNReal.ofReal (8^q * ∑' n : ℕ, powerGeometric q n) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
    (powerGeometric_nonneg q n)) ((powerGeometric_summable q).mul_left _)]
  rw [tsum_mul_left]

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Integrating the polynomial-geometric tail needs only the pointwise charge
bound and the one-dimensional tail of `H`. Dyadic support is not needed once
that tail is supplied for all indices (it is zero off the support). -/
theorem charged_moment_le (q B : ℕ) (hB : 1 ≤ B) (H N : Ω → ℕ) (hH : Measurable H)
    (hcharge : ∀ ω, N ω ≤ 8 * H ω)
    (htail : ∀ h : ℕ, 2 * B < h → μ {ω | H ω = h} ≤ (2 : ℝ≥0∞)⁻¹ ^ h) :
    (∫⁻ ω, (N ω : ℝ≥0∞)^q ∂μ) ≤ ENNReal.ofReal (momentFactor q * (B : ℝ)^q) := by
  let tail (h : ℕ) : ℝ≥0∞ := if 2*B < h then (8 * (h : ℝ≥0∞))^q else 0
  let F (h : ℕ) : ℝ≥0∞ := tail h * (μ.map H) {h}
  have hmap (h : ℕ) : (μ.map H) {h} = μ {ω | H ω = h} := by
    rw [Measure.map_apply hH (measurableSet_singleton h)]
    rfl
  have hF₀ : F 0 = 0 := by simp [F, tail]
  have htailIntegral : (∫⁻ ω, tail (H ω) ∂μ) ≤
      ENNReal.ofReal (8^q * ∑' h : ℕ, powerGeometric q h) := by
    calc
      _ = ∫⁻ h, tail h ∂(μ.map H) := (lintegral_map (measurable_of_countable tail) hH).symm
      _ = ∑' h, F h := lintegral_countable' tail
      _ = ∑' h, F (h+1) := by rw [tsum_eq_zero_add' ENNReal.summable, hF₀, zero_add]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (8^q * powerGeometric q n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        rw [← tailTerm_eq]
        by_cases hn : 2 * B < n + 1
        · simp only [F, tail, ite_eq_left hn, hmap]
          exact mul_le_mul_of_nonneg_left (htail (n+1) hn) zero_le
        · simp [F, tail, hn]
      _ = _ := tsum_scaled_powerGeometric q
  have hbody (ω : Ω) : (N ω : ℝ≥0∞)^q ≤ (16*(B : ℝ≥0∞))^q + tail (H ω) := by
    have hc : (N ω : ℝ≥0∞) ≤ 8 * (H ω : ℝ≥0∞) := by exact_mod_cast hcharge ω
    have hp := pow_le_pow_left₀ zero_le hc q
    by_cases hh : 2 * B < H ω
    · simp only [tail, ite_eq_left hh]
      exact hp.trans (le_add_of_nonneg_left zero_le)
    · have hb : (H ω : ℝ≥0∞) ≤ 2 * (B : ℝ≥0∞) := by exact_mod_cast (le_of_not_gt hh)
      have hmul : 8 * (H ω : ℝ≥0∞) ≤ 16 * (B : ℝ≥0∞) := by
        calc
          _ ≤ 8 * (2 * (B : ℝ≥0∞)) := mul_le_mul_of_nonneg_left hb zero_le
          _ = _ := by rw [← mul_assoc]; norm_num
      simp only [tail, ite_eq_right hh, add_zero]
      exact hp.trans (pow_le_pow_left₀ zero_le hmul q)
  have hBc : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBq : (1 : ℝ) ≤ (B : ℝ)^q := one_le_pow₀ hBc
  have hs : 0 ≤ ∑' h : ℕ, powerGeometric q h := tsum_nonneg (powerGeometric_nonneg q)
  calc
    _ ≤ ∫⁻ ω, (16*(B : ℝ≥0∞))^q + tail (H ω) ∂μ := lintegral_mono hbody
    _ = (16*(B : ℝ≥0∞))^q + ∫⁻ ω, tail (H ω) ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const]
      simp
    _ ≤ (16*(B : ℝ≥0∞))^q + ENNReal.ofReal (8^q * ∑' h : ℕ, powerGeometric q h) :=
      add_le_add le_rfl htailIntegral
    _ = ENNReal.ofReal ((16*(B : ℝ))^q + 8^q * ∑' h : ℕ, powerGeometric q h) := by
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hs),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num : 0 ≤ (16 : ℝ))]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold momentFactor
      rw [add_mul, mul_pow]
      exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg (by positivity) hs) hBq)

end Moments

/-- The manuscript's dimensionless size threshold. -/
def baseSize (γ a m : ℝ) : ℕ := max 1 ⌈16*γ*m/a⌉₊

theorem baseSize_le {k : ℕ} (w : Fin k → ℝ) (a γ m : ℝ) (ha : 0 < a) (hγ : 0 ≤ γ)
    (hm : 0 ≤ m) (hsum : (∑ i, w i) = 1) (hw : ∀ i, w i ≤ 2*a) :
    (baseSize γ a m : ℝ) ≤ 32*(1+γ*k*m) := by
  have hweight : 1 ≤ 2*a*k := by
    calc
      _ = ∑ i, w i := hsum.symm
      _ ≤ ∑ _i : Fin k, 2*a := Finset.sum_le_sum fun i _ => hw i
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hratio : 16*γ*m/a ≤ 32*γ*k*m := by
    apply (div_le_iff₀ ha).2
    calc
      _ = (16*γ*m)*1 := by ring
      _ ≤ (16*γ*m)*(2*a*k) := mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by ring
  have hceil : (⌈16*γ*m/a⌉₊ : ℝ) < 16*γ*m/a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmean : 0 ≤ γ * (k : ℝ) * m := by positivity
  rw [baseSize, Nat.cast_max]
  norm_num only [Nat.cast_one]
  exact max_le (by linarith) (by linarith)

section Endpoint

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The comparator hypotheses suffice with the same constants. In the round,
`p.Valid` supplies positivity of `γ` and the two bounds on `C₁,C₃`. -/
theorem burnt_probe_moments {k : ℕ} (w : Fin k → ℝ) (a γ m C₁ C₃ : ℝ)
    (ha : 0 < a) (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hsum : (∑ i, w i) = 1)
    (hw : ∀ i, a ≤ w i ∧ w i ≤ 2*a)
    (hC₁ : probeConstant 1 ≤ C₁) (hC₃ : probeConstant 3 ≤ C₃)
    (H N : Ω → ℕ) (hH : Measurable H) (_hN : Measurable N)
    (htrace : ∀ ω, (H ω = 0 ∧ N ω = 0) ∨ (∃ i, H ω = 2^i) ∧ N ω < 8*H ω)
    (htail : ∀ h : ℕ, 2 * baseSize γ a m < h → μ {ω | H ω = h} ≤ (2 : ℝ≥0∞)⁻¹ ^ h) :
    (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (C₁*(1+γ*k*m)) ∧
    (∫⁻ ω, (N ω : ℝ≥0∞)^3 ∂μ) ≤ ENNReal.ofReal (C₃*(1+γ*k*m)^3) := by
  have hcharge (ω : Ω) : N ω ≤ 8*H ω := by
    rcases htrace ω with h | h
    · simp [h.1, h.2]
    · exact h.2.le
  have hB : 1 ≤ baseSize γ a m := le_max_left _ _
  have hscale := baseSize_le w a γ m ha hγ hm hsum (fun i => (hw i).2)
  have hone : 0 ≤ 1 + γ*(k : ℝ)*m := by positivity
  have hgeneral (q : ℕ) (C : ℝ) (hC : probeConstant q ≤ C) :
      (∫⁻ ω, (N ω : ℝ≥0∞)^q ∂μ) ≤ ENNReal.ofReal (C*(1+γ*k*m)^q) := by
    refine (charged_moment_le μ q _ hB H N hH hcharge htail).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ momentFactor q * (32*(1+γ*k*m))^q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale q)
          (momentFactor_nonneg q)
      _ = probeConstant q * (1+γ*k*m)^q := by rw [probeConstant, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (pow_nonneg hone _)
  exact ⟨by simpa only [pow_one] using hgeneral 1 C₁ hC₁, hgeneral 3 C₃ hC₃⟩

end Endpoint

end RandomizedProportionalCake.Upper.ProbeMoments
