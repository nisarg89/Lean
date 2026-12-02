import BalancedFairDivision.Addendum.HeterogeneousDeterministicLower
import BalancedFairDivision.Addendum.HeterogeneousRandomLowerAssembly
import BalancedFairDivision.Addendum.CommonLowerAssembly

/-! Contract: `thm:heterogeneous-lower`, deterministic clause.

For m = nq with n ≥ 2 and integers 1 ≤ k < q, every deterministic adaptive
algorithm computing a balanced EF[k,k] allocation with heterogeneous valuations
makes Ω(n²(1-k/q) + n·log(q/k)) value queries in the worst case, summed over the
agents' oracles. The constant c = 1/8 is absolute. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open FairDivision FairDivision.BF.Addendum

theorem clog_ge_logb_div (q k : ℕ) (hk : 1 ≤ k) (hkq : k < q) :
    Real.logb 2 ((q : ℝ) / k) ≤ (Nat.clog 2 ((q - 1) / k + 1) : ℝ) := by
  have hnat : q ≤ ((q - 1) / k + 1) * k := by
    have h := Nat.div_add_mod (q - 1) k
    have hmod := Nat.mod_lt (q - 1) (show 0 < k by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_comm ((q - 1) / k) k]
    omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hx_pos : (0 : ℝ) < ((q - 1) / k + 1 : ℕ) := by positivity
  have hdiv : (q : ℝ) / k ≤ ((q - 1) / k + 1 : ℕ) := by
    rw [div_le_iff₀ hk']
    exact_mod_cast hnat
  have hpow : ((q - 1) / k + 1 : ℕ) ≤ 2 ^ Nat.clog 2 ((q - 1) / k + 1) :=
    Nat.le_pow_clog (by norm_num) _
  have hpowR : ((q - 1) / k + 1 : ℕ) ≤ (2 : ℝ) ^ Nat.clog 2 ((q - 1) / k + 1) := by
    exact_mod_cast hpow
  calc Real.logb 2 ((q : ℝ) / k)
      ≤ Real.logb 2 (((q - 1) / k + 1 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (div_pos hq' hk') hdiv
    _ ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 ((q - 1) / k + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) hx_pos hpowR
    _ = (Nat.clog 2 ((q - 1) / k + 1) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem heterogeneous_lower_deterministic :
    ∃ c : ℝ, 0 < c ∧ ∀ (n q k : ℕ), 2 ≤ n → 1 ≤ k → k < q →
      ∀ program : HeterogeneousCoverage.ValueProgram n (n * q) (Allocation n (n * q)),
        (∀ v, HeterogeneousCoverage.NormalizedMonotone v →
          IsBalanced (program.run v).1 ∧ IsEFkk k v (program.run v).1) →
        ∃ v, HeterogeneousCoverage.NormalizedMonotone v ∧
          c * ((n : ℝ) ^ 2 * (1 - (k : ℝ) / q) +
              (n : ℝ) * Real.logb 2 ((q : ℝ) / k)) ≤
            (program.run v).2.length := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro n q k hn hk hkq program correct
  by_contra hneg
  simp only [not_exists, not_and, not_le] at hneg
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hkqR : (k : ℝ) < q := by exact_mod_cast hkq
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqkpos : (0 : ℝ) < (q : ℝ) - k := by linarith
  have hL0 : 0 ≤ Real.logb 2 ((q : ℝ) / k) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hkR, one_mul]
    exact_mod_cast hkq.le
  have hC : Real.logb 2 ((q : ℝ) / k) ≤ (Nat.clog 2 ((q - 1) / k + 1) : ℝ) :=
    clog_ge_logb_div q k hk hkq
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.logb 2 ((q : ℝ) / k) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ, C = Nat.clog 2 ((q - 1) / k + 1) := ⟨_, rfl⟩
  rw [← hLdef] at hneg hL0 hC
  rw [← hCdef] at hC
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ,
      X = (n : ℝ) ^ 2 * (1 - (k : ℝ) / q) + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← hXdef] at hneg
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    have h1 : 0 ≤ 1 - (k : ℝ) / q := by
      rw [sub_nonneg, div_le_one hqR]
      exact hkqR.le
    have h2 := mul_nonneg (sq_nonneg (n : ℝ)) h1
    have h3 := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hL0
    linarith
  have hcap : ∀ v, HeterogeneousCoverage.NormalizedMonotone v →
      (program.run v).2.length ≤ ⌊(1 / 8 : ℝ) * X⌋₊ := by
    intro v hv
    exact Nat.le_floor (hneg v hv).le
  have hdet := HeterogeneousDeterministicLower.heterogeneous_deterministic_lower hn hk hkq
    program correct hcap
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌊(1 / 8 : ℝ) * X⌋₊ := ⟨_, rfl⟩
  rw [← hBdef] at hdet
  rw [← hCdef] at hdet
  have hBle : (B : ℝ) ≤ (1 / 8 : ℝ) * X := by
    rw [hBdef]
    exact Nat.floor_le (mul_nonneg (by norm_num) hX0)
  have hR := Nat.cast_le (α := ℝ) |>.mpr hdet
  have h1n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hqk : ((q - k : ℕ) : ℝ) = (q : ℝ) - k := Nat.cast_sub hkq.le
  push_cast [h1n, hqk] at hR
  have hnm : n ≤ 4 * (n / 2) := by omega
  have hnmR : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnm
  have hA : (n : ℝ) ^ 2 / 2 * ((q : ℝ) - k) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - k) := by
    refine mul_le_mul_of_nonneg_right ?_ hqkpos.le
    nlinarith
  have hm4 : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by linarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hLC : (n : ℝ) / 4 * L ≤ ((n / 2 : ℕ) : ℝ) * C := by
    nlinarith [mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4),
      mul_le_mul_of_nonneg_right hm4 hC0]
  have hB' : (q : ℝ) * ((n : ℝ) / 4 * L) ≤ (q : ℝ) * (((n / 2 : ℕ) : ℝ) * C) :=
    mul_le_mul_of_nonneg_left hLC hqR.le
  have hBX : 2 * ((q : ℝ) * B) ≤ (q : ℝ) * X / 4 := by
    have := mul_le_mul_of_nonneg_left hBle (by positivity : (0 : ℝ) ≤ 2 * q)
    linarith
  have hid : (q : ℝ) * X = (n : ℝ) ^ 2 * ((q : ℝ) - k) + (q : ℝ) * n * L := by
    have hqk' : (q : ℝ) * ((k : ℝ) / q) = k := by
      field_simp
    rw [hXdef]
    linear_combination (-(n : ℝ) ^ 2) * hqk'
  have hpos : 0 < (n : ℝ) ^ 2 * ((q : ℝ) - k) := mul_pos (by positivity) hqkpos
  linarith

/-- Contract: `thm:heterogeneous-lower`, randomized clause at k = 1.

For n ≥ 2, q ≥ 2 and heterogeneous normalized monotone valuations, any adaptive
randomized program that, on every normalized monotone instance `v`, is balanced
and EF[1,1] with probability at least 2/3, and whose expected number of queries
summed over the agents' oracles is at most `Q` uniformly, satisfies
`c · (n² + n · log₂ q) ≤ Q + 1` for the absolute constant `c = 1/12576`.

The additive `+1` is the convention of the certified common-valuation contract
(`CommonLower.lean`). The available assemblies give the bounds
`n² < 12288·Q + 1024` (quadratic term) and `n·log₂ q < 288·Q + 96` (log term),
which do not yield the constant-free inequality `c·X ≤ Q`. -/
theorem heterogeneous_lower_randomized :
    ∃ c : ℝ, 0 < c ∧ ∀ (n q : ℕ), 2 ≤ n → 2 ≤ q →
      ∀ (Seed : Type) [MeasurableSpace Seed] (μ : MeasureTheory.Measure Seed)
        [MeasureTheory.IsProbabilityMeasure μ]
        (program : Seed → HeterogeneousCoverage.ValueProgram n (n * q) (Allocation n (n * q)))
        (Q : NNReal),
        (∀ v : Fin n → Finset (Fin (n * q)) → ℝ, HeterogeneousCoverage.NormalizedMonotone v →
          Measurable (fun seed => ((program seed).run v).2.length) ∧
          (∫⁻ seed, (((program seed).run v).2.length : ENNReal) ∂μ) ≤ Q ∧
          MeasurableSet {seed | IsBalanced ((program seed).run v).1 ∧
            IsEF11 v ((program seed).run v).1} ∧
          2 / 3 ≤ μ {seed | IsBalanced ((program seed).run v).1 ∧
            IsEF11 v ((program seed).run v).1}) →
        c * ((n : ℝ) ^ 2 + (n : ℝ) * Real.logb 2 (q : ℝ)) ≤ (Q : ℝ) + 1 := by
  refine ⟨1 / 12576, by norm_num, ?_⟩
  intro n q hn hq Seed _ μ _ program Q hsucc
  have hnpos : 0 < n := by omega
  have hnm : n < n * q := by nlinarith
  have hnorm : ∀ v : Finset (Fin (n * q)) → ℝ, v ∅ = 0 → Monotone v →
      HeterogeneousCoverage.NormalizedMonotone (fun _ : Fin n => v) :=
    fun v h0 hm _ => ⟨h0, hm⟩
  -- Logarithmic term: the common-valuation lower bound, applied to the common
  -- restrictions `fun _ => v` of the heterogeneous hypotheses.
  have guarantee : CommonLowerAssembly.CommonProgramGuarantee μ program Q :=
    { queries := fun v h0 hm => (hsucc _ (hnorm v h0 hm)).1
      expected := fun v h0 hm => (hsucc _ (hnorm v h0 hm)).2.1
      measSuccess := fun v h0 hm => (hsucc _ (hnorm v h0 hm)).2.2.1
      success := fun v h0 hm => (hsucc _ (hnorm v h0 hm)).2.2.2 }
  have hlog := CommonLowerAssembly.commonlower hn hnm μ program Q guarantee
  have hup : upperSize n (n * q) = q := by
    simp [upperSize, Nat.mul_div_cancel_left q hnpos]
  rw [hup] at hlog
  -- Quadratic term: the hard-family bound, on the threshold profiles.
  have hquad : (n : ℝ) ^ 2 < 12288 * (Q : ℝ) + 1024 := by
    have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Q.2
    by_cases hn32 : 32 ≤ n
    · have hqueries : ∀ marked ∈ HeterogeneousRandomTranscript.profiles
          (Finset.univ : Finset (Fin (n * q))),
          Measurable (fun seed =>
            ((program seed).run (HeterogeneousCoverage.thresholdOracle q marked)).2.length) :=
        fun marked _ => (hsucc _ (HeterogeneousCoverage.thresholdOracle_normalizedMonotone
          q marked)).1
      have hexpected : ∀ marked ∈ HeterogeneousRandomTranscript.profiles
          (Finset.univ : Finset (Fin (n * q))),
          (∫⁻ seed, ((((program seed).run (HeterogeneousCoverage.thresholdOracle q marked)).2.length
            : ℕ) : ENNReal) ∂μ) ≤ Q :=
        fun marked _ => (hsucc _ (HeterogeneousCoverage.thresholdOracle_normalizedMonotone
          q marked)).2.1
      have hmeas : ∀ marked ∈ HeterogeneousRandomTranscript.profiles
          (Finset.univ : Finset (Fin (n * q))),
          MeasurableSet {seed | HeterogeneousRandomLowerAssembly.valueRunSuccess (q := q)
            (program seed) marked} :=
        fun marked _ => (hsucc _ (HeterogeneousCoverage.thresholdOracle_normalizedMonotone
          q marked)).2.2.1
      have hsuccess : ∀ marked ∈ HeterogeneousRandomTranscript.profiles
          (Finset.univ : Finset (Fin (n * q))),
          2 / 3 ≤ μ {seed | HeterogeneousRandomLowerAssembly.valueRunSuccess (q := q)
            (program seed) marked} :=
        fun marked _ => (hsucc _ (HeterogeneousCoverage.thresholdOracle_normalizedMonotone
          q marked)).2.2.2
      have h := HeterogeneousRandomLowerAssembly.expected_value_queries_lower μ hn32 hq program
        (fun _ => ⟨0, hnpos⟩) Q hqueries hexpected hmeas hsuccess
      linarith
    · have h32 : (n : ℝ) < 32 := by
        exact_mod_cast (show n < 32 by omega)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  have hX : (n : ℝ) * Real.logb 2 (q : ℝ) < 288 * (Q : ℝ) + 96 := by
    linarith
  linarith

end FairDivision.BF.Headlines
