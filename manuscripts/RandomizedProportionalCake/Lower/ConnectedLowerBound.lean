import RandomizedProportionalCake.Lower.TableCompiler
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! The connected Robertson–Webb lower bound for goods and burnt cake. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.ConnectedLowerBound

open FairDivision.Cake

open HardMeasures MeasureTheory PhysicalReplay TableCompiler
open scoped ENNReal

theorem exists_hardInput_expectedQueries_ge {n : ℕ} (hn : 2 ≤ n) (kind : Kind) (p : Protocol n)
    (hp : p.Solves kind (fun _ D => D.Connected)) :
    ∃ input : Information.HardInput n,
      (simPolicy hn kind input.2.val).Legal (profile hn kind input.2.val) ∧
        ENNReal.ofReal (Information.informationBound n) ≤
          2 * p.expectedQueries (profile hn kind input.2.val) (simPolicy hn kind input.2.val) := by
  choose horizon fuel hs using exists_compileAt_correctAt hn kind p hp
  let q (input : Information.HardInput n) :=
    p.queryCost (profile hn kind input.2.val) (simPolicy hn kind input.2.val)
  let _ : IsProbabilityMeasure seedLaw := by
    unfold seedLaw
    infer_instance
  obtain ⟨input, hb⟩ := Information.exists_hardInput_seed_average seedLaw
    (fun seed => compileAt p kind seed (horizon seed)) 2 0 q
    (fun input => (Replay.measurable_queryCost p _ _).aemeasurable)
    (fun seed => ⟨fuel seed, (hs seed).1, by simpa [q] using (hs seed).2⟩)
  refine ⟨input, simPolicy_legal hn kind input.2.val, ?_⟩
  simpa [q, Protocol.expectedQueries] using hb

theorem factorial_information_growth :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        2 * (c * (n : ℝ) * Real.log (n : ℝ)) ≤ Information.informationBound n := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let c : ℝ := (1 / 4) / Real.log 3
  refine ⟨c, div_pos (by norm_num) hlog3, max 2 (Nat.ceil (Real.exp 2)), le_max_left _ _, ?_⟩
  intro n hn
  have hn₀ : 2 ≤ n := (le_max_left _ _).trans hn
  have hexp : Real.exp 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hlog : 2 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hmul : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) - 2) :=
    mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hlog)
  have hst := Stirling.le_log_factorial_stirling (show n ≠ 0 by omega)
  apply (le_div_iff₀ hlog3).2
  calc
    2 * (c * (n : ℝ) * Real.log (n : ℝ)) * Real.log 3 =
        (n : ℝ) * Real.log (n : ℝ) / 2 := by
      unfold c
      field_simp [hlog3.ne']
      ring
    _ ≤ Real.log (n.factorial : ℝ) := by linarith only [hlog, hpi, hmul, hst]

end RandomizedProportionalCake.ConnectedLowerBound

namespace RandomizedProportionalCake

open FairDivision.Cake ConnectedLowerBound HardMeasures PhysicalReplay
open scoped ENNReal

/-- Manuscript Theorem 3, with no provenance requirement on output endpoints. -/
theorem connected_queries_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (kind : Kind) (p : Protocol n),
        p.Solves kind (fun _ D => D.Connected) →
        ∃ profile policy, policy.Legal profile ∧
          ENNReal.ofReal (c * (n : ℝ) * Real.log (n : ℝ)) ≤ p.expectedQueries profile policy := by
  obtain ⟨c, hc, n₀, hn₀, hgrowth⟩ := factorial_information_growth
  refine ⟨c, hc, n₀, hn₀, fun n hn kind p hp => ?_⟩
  have hn' := hn₀.trans hn
  obtain ⟨input, hlegal, hb⟩ := exists_hardInput_expectedQueries_ge hn' kind p hp
  refine ⟨profile hn' kind input.2.val, simPolicy hn' kind input.2.val, hlegal, ?_⟩
  have h := (ENNReal.ofReal_le_ofReal (hgrowth n hn)).trans hb
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
    (by simpa using h)

end RandomizedProportionalCake
