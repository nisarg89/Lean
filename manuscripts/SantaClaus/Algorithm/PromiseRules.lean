import SantaClaus.Algorithm.PromiseDP
import SantaClaus.Algorithm.Specializations

/-! Decision criteria for the large-agent branch and the single-agent exception. -/
noncomputable section
namespace SantaClaus

def allToFirst (I : Inst) : Alloc I := fun _ => some ⟨0, I.hn⟩

theorem one_agent_exact (I : Inst) (hn : I.n = 1) :
    score I (allToFirst I) = opt I := by
  apply le_antisymm (Finset.le_sup' (score I) (Finset.mem_univ _))
  obtain ⟨a, _, _, ha⟩ := (Capped.optimum I).2
  refine (Finset.le_inf'_iff _ _).2 fun i _ => (ha i).trans ?_
  refine Finset.sum_le_sum fun g _ => ?_
  have hi : allToFirst I g = some i := by
    unfold allToFirst
    congr 1
    apply Fin.ext
    simp
    omega
  rw [hi, ite_eq_left rfl]
  split <;> [exact le_rfl; exact I.nonneg i g]

theorem large_promise_machine (h : UniformGuarantee) :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ (I : Inst) (b : ℕ), 0 < b →
      gapCutoff C b ≤ I.n → ∃ a : Alloc I,
        Runs M (request I (2*b)) (out I a)
          ((C : ℝ) * (I.n : ℝ)^(C*(2*b)) * (bits I + 1 : ℝ)^d) ∧
        (1 ≤ opt I → 1 ≤ (I.n : ℚ) * (score I a)^b) ∧
        ((opt I : ℝ) < (I.n : ℝ)^(-(1 / (b : ℝ))) →
          (I.n : ℚ) * (score I a)^b < 1) := by
  obtain ⟨M, C, d, hC, hM⟩ := fixed_of_uniform h
  refine ⟨M, C, d, hC, fun I b hb hcut => ?_⟩
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hε : 1 / (2 * (b : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  obtain ⟨a, ha, hs⟩ := hM _ (by positivity) hε I
  have he : ⌈1 / (1 / (2 * (b : ℝ)))⌉₊ = 2*b := by
    rw [one_div_one_div, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Nat.ceil_natCast]
  have htime : (C : ℝ) / (1 / (2 * (b : ℝ))) = (↑(C*(2*b)) : ℝ) := by
    rw [div_div_eq_mul_div, div_one]
    push_cast
    rfl
  rw [he, htime, Real.rpow_natCast] at ha
  rw [one_div_one_div] at hs
  have hnon := score_nonnegative I a
  have hnon' : (0 : ℝ) ≤ score I a := by exact_mod_cast hnon
  have ht := gap_power_test I.hn hb hnon
  refine ⟨a, ha, ?_, ?_⟩
  · intro hyes
    apply ht.mpr
    have hpos : (0 : ℝ) < I.n := by exact_mod_cast I.hn
    rw [Real.rpow_neg hpos.le, inv_le_iff_one_le_mul₀' (by positivity)]
    have hyes' : (1 : ℝ) ≤ opt I := by exact_mod_cast hyes
    exact hyes'.trans (hs.trans (mul_le_mul_of_nonneg_right
      (gap_large_factor hb I.hn hcut) hnon'))
  · intro hno
    apply lt_of_not_ge
    intro htest
    have hopt : score I a ≤ opt I := Finset.le_sup' (score I) (Finset.mem_univ _)
    exact hno.not_ge ((ht.mp htest).trans (by exact_mod_cast hopt))

end SantaClaus
