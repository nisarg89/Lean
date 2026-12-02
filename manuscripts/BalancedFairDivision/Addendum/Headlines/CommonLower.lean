import BalancedFairDivision.Addendum.CommonLowerAssembly

/-! Contract: `thm:common-lower`. For n ≥ 2 and m > n, computing a balanced
EF[1,1] allocation with a common valuation requires Ω(n log q) queries to that
valuation in the worst case, where q = ⌈m/n⌉. The bound holds for adaptive
randomized algorithms with success probability ≥ 2/3 on every instance, with cost
measured by a uniform worst-case expected query count Q.

Stated as: there is an absolute constant c > 0 such that any such randomized
program with expected-cost bound Q satisfies c · n · log₂ q ≤ Q + 1. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum HeterogeneousCoverage

theorem common_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ), 2 ≤ n → n < m →
      ∀ (Q : NNReal),
        (∃ (Seed : Type) (_ : MeasurableSpace Seed) (μ : MeasureTheory.Measure Seed)
            (_ : MeasureTheory.IsProbabilityMeasure μ)
            (program : Seed → ValueProgram n m (Allocation n m)),
          (∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
            Measurable (fun seed => ((program seed).run (fun _ => v)).2.length)) ∧
          (∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
            MeasurableSet {seed | IsBalanced ((program seed).run (fun _ => v)).1 ∧
              IsEF11 (fun _ => v) ((program seed).run (fun _ => v)).1}) ∧
          (∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
            2 / 3 ≤ μ {seed | IsBalanced ((program seed).run (fun _ => v)).1 ∧
              IsEF11 (fun _ => v) ((program seed).run (fun _ => v)).1}) ∧
          (∀ v : Finset (Fin m) → ℝ, v ∅ = 0 → Monotone v →
            (∫⁻ seed, (((program seed).run (fun _ => v)).2.length : ENNReal) ∂μ) ≤ Q)) →
        c * (n : ℝ) * Real.logb 2 (upperSize n m : ℝ) ≤ (Q : ℝ) + 1 := by
  refine ⟨1 / 288, by norm_num, ?_⟩
  intro n m hn hnm Q hex
  obtain ⟨Seed, inst, μ, hprob, program, hmeas, hmeasS, hsucc, hexp⟩ := hex
  have guarantee : CommonLowerAssembly.CommonProgramGuarantee μ program Q :=
    { queries := hmeas
      expected := hexp
      measSuccess := hmeasS
      success := hsucc }
  have h := CommonLowerAssembly.commonlower hn hnm μ program Q guarantee
  have hdiv : 1 ≤ m / n := Nat.div_pos (by omega) (by omega)
  have hq1 : 1 ≤ upperSize n m := by
    unfold upperSize
    omega
  have hlog : (0 : ℝ) ≤ Real.logb 2 (upperSize n m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hq1)
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [mul_nonneg hnn hlog]

end FairDivision.BF.Headlines
