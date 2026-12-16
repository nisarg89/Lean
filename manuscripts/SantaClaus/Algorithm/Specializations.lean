import SantaClaus.Algorithm.Depth
import SantaClaus.Algorithm.Threshold
import Algorithms.SC.Compose

/-! Specializations of the uniform guarantee, including the cost of writing the request. -/
noncomputable section
namespace SantaClaus

def UniformGuarantee : Prop :=
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ (I : Inst) (b : ℕ), 1 ≤ b →
      approxRun M I (request I b)
        ((C : ℝ) * ((I.n : ℝ) ^ (1 / (b : ℝ)) + lg I.n ^ 3))
        ((C : ℝ) * (I.n : ℝ)^(C * b) * (bits I + 1 : ℝ)^d)

theorem fixed_of_uniform (h : UniformGuarantee) :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ I : Inst,
      approxRun M I (request I ⌈1 / ε⌉₊)
        ((C : ℝ) * (1 / ε)^3 * (I.n : ℝ)^ε)
        ((C : ℝ) * (I.n : ℝ)^((C : ℝ) / ε) * (bits I + 1 : ℝ)^d) := by
  obtain ⟨M, C, d, hC, hM⟩ := h
  refine ⟨M, 217 * C, d, by positivity, fun ε hε h₁ I => ?_⟩
  obtain ⟨hb, hb', hfactor⟩ := fixed_accuracy_rates hε h₁ I.hn
  obtain ⟨a, ha, hs⟩ := hM I _ hb
  refine ⟨a, ha.mono ?_, hs.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have hn : (1 : ℝ) ≤ I.n := by exact_mod_cast I.hn
    have he : (↑(C * ⌈1 / ε⌉₊) : ℝ) ≤ (↑(217 * C) : ℝ) / ε := by
      push_cast
      calc
        _ ≤ C * (2 / ε) := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = 2 * C / ε := by ring
        _ ≤ _ := by gcongr; norm_num
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
    · push_cast
      linarith
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn he
  · push_cast
    linarith [mul_le_mul_of_nonneg_left hfactor (show (0 : ℝ) ≤ C by positivity)]
  · exact_mod_cast score_nonnegative I a

theorem quasi_of_uniform (h : UniformGuarantee) :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ I : Inst,
      approxRun M I (encode I) ((C : ℝ) * lg (2 * I.n)^3)
        ((C : ℝ) * (I.n : ℝ) ^ ((C : ℝ) * lg (2 * I.n) / max 1 (lg (lg (2 * I.n)))) *
          (bits I + 1 : ℝ)^d) := by
  obtain ⟨M, C, d, hC, hM⟩ := h
  obtain ⟨P, K, e, hP⟩ := chosenDepth_machine
  let A := 5 * C + 2 * K + 1
  refine ⟨compose P M, A, max d e, Nat.succ_pos _, fun I => ?_⟩
  obtain ⟨hb, hfactor, hb'⟩ := chosenDepth_rates I.hn
  obtain ⟨a, ha, hs⟩ := hM I _ hb
  have hn : (1 : ℝ) ≤ I.n := by exact_mod_cast I.hn
  let L := lg (2 * I.n)
  let D := max 1 (lg L)
  have hL : 1 ≤ L := (roundsLog_bounds I.hn).1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : (A : ℝ) = 5 * C + 2 * K + 1 := by unfold A; push_cast; rfl
  refine ⟨a, ((hP I).comp ha).mono ?_, hs.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · let q := (A : ℝ) * L / D
    let z := (bits I + 1 : ℝ)
    have hq : (↑(C * chosenDepth I.n) : ℝ) ≤ q := by
      unfold q
      rw [Nat.cast_mul]
      calc
        _ ≤ C * (4 * L / D) := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = 4 * C * L / D := by ring
        _ ≤ _ := by
          have hC' : 4 * (C : ℝ) ≤ A := by linarith
          have hL' : 0 ≤ L := by linarith
          gcongr
    have hp : (I.n : ℝ) ^ (C * chosenDepth I.n) ≤ (I.n : ℝ)^q := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn hq
    have hp' : 1 ≤ (I.n : ℝ)^q := Real.one_le_rpow hn (le_trans (by positivity) hq)
    have hz : 1 ≤ z := by unfold z; simp
    let w := (I.n : ℝ)^q * z^(max d e)
    have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le hp' (one_le_pow₀ hz)
    have hpre : z^e ≤ w := by
      exact (pow_le_pow_right₀ hz (le_max_right d e)).trans
        (le_mul_of_one_le_left (by positivity) hp')
    have hmain : (I.n : ℝ) ^ (C * chosenDepth I.n) * z^d ≤ w :=
      mul_le_mul hp (pow_le_pow_right₀ hz (le_max_left d e)) (by positivity) (by positivity)
    have hpre' := mul_le_mul_of_nonneg_left hpre (show (0 : ℝ) ≤ K by positivity)
    have hmain' := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ C by positivity)
    change (K : ℝ) * z^e + _ + 1 + C * (I.n : ℝ)^(C * chosenDepth I.n) * z^d ≤ A * (I.n : ℝ)^q * z^(max d e)
    rw [mul_assoc (A : ℝ)]
    change _ ≤ A * w
    rw [hA]
    have hout : ((request I (chosenDepth I.n)).length : ℝ) ≤ K * z^e := (hP I).length_le
    linarith [show 0 ≤ (C : ℝ) * w by positivity]
  · have hC' : 5 * (C : ℝ) ≤ A := by linarith
    have hpow : 0 ≤ L^3 := pow_nonneg (by linarith) _
    exact (mul_le_mul_of_nonneg_left hfactor (show (0 : ℝ) ≤ C by positivity)).trans
      (by rw [← mul_assoc, mul_comm (C : ℝ)]; exact mul_le_mul_of_nonneg_right hC' hpow)
  · exact_mod_cast score_nonnegative I a

end SantaClaus
