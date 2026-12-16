import SantaClaus.Algorithm.PromiseRules

/-! Round the target upward to a reciprocal integer after reserving a factor of two. -/
noncomputable section
namespace SantaClaus.PromiseTest

def denom (n b : ℕ) := ⌈((n+1:ℕ):ℝ)^(1/(b:ℝ))⌉₊ - 1

theorem denom_bounds {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    1 ≤ denom n b ∧ denom n b ≤ n ∧
    (denom n b : ℝ) ≤ (n:ℝ)^(1/(b:ℝ)) ∧
    (n:ℝ)^(1/(b:ℝ)) ≤ 2*denom n b := by
  let A := denom n b
  let s := ⌈((n+1:ℕ):ℝ)^(1/(b:ℝ))⌉₊
  have hs : 1 < s := by
    apply lt_of_not_ge
    intro h
    have := (depth_root_le_iff (n+1) b 1 hb).mp h
    rw [one_pow] at this
    omega
  have hA : 1 ≤ A := by change 1 ≤ s - 1; omega
  have ha : A+1 = s := by change s-1+1 = s; omega
  have hn' : n < (A+1)^b := (depth_root_le_iff (n+1) b _ hb).mp ha.ge
  have hl : A^b ≤ n := by
    by_contra! hlt
    have hu : s ≤ A := (depth_root_le_iff (n+1) b A hb).mpr hlt
    omega
  refine ⟨hA,(Nat.le_self_pow hb.ne' A).trans hl,?_,?_⟩
  · rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
      (by positivity),Real.rpow_natCast]
    exact_mod_cast hl
  · apply (Nat.le_ceil _).trans
    have hu : ⌈(n:ℝ)^(1/(b:ℝ))⌉₊ ≤ 2*A :=
      ((depth_root_le_iff n b (A+1) hb).mpr hn'.le).trans (by omega)
    exact_mod_cast hu

def Covers (C : ℕ) (I : Inst) (b : ℕ) (a : Alloc I) :=
  gapCutoff (2*C) b ≤ I.n → 1 ≤ opt I → 1/(denom I.n b : ℚ) ≤ score I a

theorem large_call (h : UniformGuarantee) :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ (I : Inst) (b : ℕ), 0 < b → ∃ a : Alloc I,
      Runs M (request I (2*b)) (out I a)
        ((C:ℝ) * (I.n:ℝ)^(C*(2*b)) * (bits I + 1:ℝ)^d) ∧ Covers C I b a := by
  obtain ⟨M,C,d,hC,run⟩ := fixed_of_uniform h
  refine ⟨M,C,d,hC,?_⟩
  intro I b hb
  let k := 2*b
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  obtain ⟨a,hr,ha⟩ := run (1/(k:ℝ)) (by positivity)
    ((div_le_one (by positivity)).mpr hk) I
  rw [one_div_one_div,Nat.ceil_natCast] at hr
  rw [div_div_eq_mul_div,div_one,← Nat.cast_mul,Real.rpow_natCast] at hr
  refine ⟨a,hr,?_⟩
  intro hcut hy
  obtain ⟨hA,_,_,hu⟩ := denom_bounds I.hn hb
  have hf := gap_large_factor hb I.hn hcut
  rw [one_div_one_div] at ha
  have ha' : (1:ℝ) ≤ C * (2*(b:ℝ))^3 * (I.n:ℝ)^(1/(2*(b:ℝ))) * (score I a:ℝ) := by
    apply (show (1:ℝ) ≤ opt I by exact_mod_cast hy).trans
    simpa only [k,Nat.cast_mul,Nat.cast_ofNat] using ha
  have hh : (C:ℝ) * (2*(b:ℝ))^3 * (I.n:ℝ)^(1/(2*(b:ℝ))) ≤ denom I.n b := by
    push_cast at hf
    linarith
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  rw [div_le_iff₀ (by exact_mod_cast hA : (0:ℝ) < denom I.n b),mul_comm]
  exact ha'.trans (mul_le_mul_of_nonneg_right hh (by exact_mod_cast score_nonnegative I a))

theorem large_no (I : Inst) {b : ℕ} (hb : 0 < b) (a : Alloc I)
    (h : (opt I:ℝ) < (I.n:ℝ)^(-(1/(b:ℝ)))) :
    ¬1/(denom I.n b : ℚ) ≤ score I a := by
  intro ha
  have hi : 1 / (denom I.n b:ℚ) ≤ opt I :=
    ha.trans (Finset.le_sup' (score I) (Finset.mem_univ a))
  have hr := (Rat.cast_le (K := ℝ)).mpr hi
  push_cast at hr
  obtain ⟨hA,_,hu,_⟩ := denom_bounds I.hn hb
  rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ I.n)] at h
  apply h.not_ge
  rw [one_div] at hr
  exact (inv_anti₀ (by positivity : (0:ℝ) < denom I.n b) hu).trans hr

end SantaClaus.PromiseTest
