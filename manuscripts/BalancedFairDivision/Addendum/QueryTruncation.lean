import BalancedFairDivision.Addendum.CommonCappedTranscript
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace FairDivision.BF.Addendum.QueryTruncation

open MeasureTheory
open scoped ENNReal NNReal

noncomputable def queryCap (Q : ℝ≥0) : ℕ := ⌈12 * (Q : ℝ)⌉₊

theorem measure_over_cap_le {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed)
    (queries : Seed → ℕ) (Q : ℝ≥0)
    (hqueries : AEMeasurable (fun seed => (queries seed : ℝ≥0∞)) μ)
    (hexpected : (∫⁻ seed, (queries seed : ℝ≥0∞) ∂μ) ≤ Q) :
    μ {seed | queryCap Q < queries seed} ≤ 1 / 12 := by
  have hcapReal : 12 * (Q : ℝ) ≤ ((queryCap Q + 1 : ℕ) : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (queryCap Q))
  have hcapNNReal : 12 * Q ≤ ((queryCap Q + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast hcapReal
  have hthreshold : (Q : ℝ≥0∞) ≤ (1 / 12) * ((queryCap Q + 1 : ℕ) : ℝ≥0∞) := by
    have hbound : Q ≤ (1 / 12) * ((queryCap Q + 1 : ℕ) : ℝ≥0) := by
      calc
        Q = (1 / 12 : ℝ≥0) * (12 * Q) := by rw [← mul_assoc]; norm_num
        _ ≤ _ := by gcongr
    simpa only [ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (12 : ℝ≥0) ≠ 0),
      ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr hbound
  have htail : {seed | queryCap Q < queries seed} =
      {seed | ((queryCap Q + 1 : ℕ) : ℝ≥0∞) ≤ (queries seed : ℝ≥0∞)} := by
    ext seed
    change queryCap Q < queries seed ↔ ((queryCap Q + 1 : ℕ) : ℝ≥0∞) ≤ (queries seed : ℝ≥0∞)
    rw [← ENNReal.coe_natCast (queryCap Q + 1), ← ENNReal.coe_natCast (queries seed),
      ENNReal.coe_le_coe, Nat.cast_le]
    exact Nat.succ_le_iff.symm
  rw [htail]
  have hzero : ((queryCap Q + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have htop : ((queryCap Q + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  exact (meas_ge_le_lintegral_div hqueries hzero htop).trans
    (ENNReal.div_le_of_le_mul (hexpected.trans hthreshold))

theorem success_after_truncation {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed)
    (queries : Seed → ℕ) (Q : ℝ≥0) (success cappedSuccess : Set Seed)
    (hqueries : AEMeasurable (fun seed => (queries seed : ℝ≥0∞)) μ)
    (hexpected : (∫⁻ seed, (queries seed : ℝ≥0∞) ∂μ) ≤ Q)
    (hsuccess : 2 / 3 ≤ μ success)
    (hpreserve : ∀ seed ∈ success, queries seed ≤ queryCap Q → seed ∈ cappedSuccess) :
    7 / 12 ≤ μ cappedSuccess := by
  have hcover : success ⊆ cappedSuccess ∪ {seed | queryCap Q < queries seed} := by
    intro seed hseed
    by_cases hwithin : queries seed ≤ queryCap Q
    · exact Or.inl (hpreserve seed hseed hwithin)
    · exact Or.inr (lt_of_not_ge hwithin)
  have hsum : (2 / 3 : ℝ≥0∞) ≤ μ cappedSuccess + 1 / 12 :=
    hsuccess.trans ((measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add_right (measure_over_cap_le μ queries Q hqueries hexpected) _)))
  have hadd : (7 / 12 : ℝ≥0∞) + 1 / 12 = 2 / 3 := by
    have hsumNNReal : (7 / 12 : ℝ≥0) + 1 / 12 = 2 / 3 := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_div (by norm_num : (12 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
      using congrArg (fun value : ℝ≥0 => (value : ℝ≥0∞)) hsumNNReal
  rw [← hadd] at hsum
  exact (WithTop.add_le_add_iff_right (by simp [one_div] : (1 / 12 : ℝ≥0∞) ≠ ∞)).mp hsum

open CommonCappedTranscript HeterogeneousCoverage in
theorem replay_success_after_truncation {Seed : Type*} [MeasurableSpace Seed] (μ : Measure Seed)
    {n m : ℕ} {Output : Type} (program : Seed → ValueProgram n m Output)
    (fallback : Output) (oracle : BooleanOracle n m) (correct : Output → Prop) (Q : ℝ≥0)
    (hqueries : AEMeasurable (fun seed => ((program seed |>.run (asReal oracle)).2.length : ℝ≥0∞)) μ)
    (hexpected : (∫⁻ seed, ((program seed |>.run (asReal oracle)).2.length : ℝ≥0∞) ∂μ) ≤ Q)
    (hsuccess : 2 / 3 ≤ μ {seed | correct ((program seed).run (asReal oracle)).1}) :
    7 / 12 ≤ μ {seed | correct (replay fallback (queryCap Q) (program seed)
      (transcript oracle (queryCap Q) (program seed)))} := by
  refine success_after_truncation μ (fun seed => ((program seed).run (asReal oracle)).2.length)
    Q _ _ hqueries hexpected hsuccess ?_
  intro seed hseed hwithin
  change correct (replay fallback (queryCap Q) (program seed)
    (transcript oracle (queryCap Q) (program seed)))
  rw [replay_transcript fallback oracle (program seed) hwithin]
  exact hseed


end FairDivision.BF.Addendum.QueryTruncation
