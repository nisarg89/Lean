import SantaClaus.Hardness.SparseClock
import SantaClaus.Hardness.Rates

/-! Transfer a subunit SAT exponent to a width-three traversal with polynomial overhead. -/
noncomputable section
namespace SantaClaus.Sparse

theorem fuel (ρ : ℝ) (hρ : 0 < ρ) (h : ρ < 1) (K C d : ℕ) :
    ∃ (q : ℕ) (τ : ℝ) (J : ℕ → ℕ), 0 < q ∧ 0 < τ ∧ τ < 1 ∧
      (∀ v : ℕ, let s := budget q v;
        2 ≤ J v ∧ v ≤ J v ∧
        ((24*K*s^2*v + 1 : ℕ) : ℝ)^2 * (2:ℝ)^((v:ℝ)/s) ≤ (J v : ℝ) ∧
        ∀ n : ℕ, n ≤ v + 8*K^2*s^4*v + 1 →
          (C:ℝ) * ((2:ℝ)^((n:ℝ)^ρ))^d ≤ (J v : ℝ)) ∧
      (∀ D r : ℕ, ∃ E e : ℕ, ∀ v L : ℕ, 0 < L →
        (D : ℝ) * ((L:ℝ) + J v + 1)^r ≤ (2:ℝ)^(E * (v:ℝ)^τ) * ((L:ℝ)+1)^e) := by
  obtain ⟨q,τ,hq⟩ := exponents ρ hρ h
  let A := (1+8*(K:ℝ)^2)^ρ
  let B := 2+2*q+(24*K+1)+C+⌈A⌉₊
  let m := 9+d
  refine ⟨q,τ,fun v => clock B τ v ^ m,hq.positive,hq.first,hq.last,?_,
    deadline hq.first hq.last B m⟩
  intro v
  let z := clock B τ v
  have hb : 2 ≤ B := by unfold B; omega
  have ha : A ≤ (B:ℝ) := (Nat.le_ceil A).trans
    (by exact_mod_cast (show ⌈A⌉₊ ≤ B by unfold B; omega))
  have hh := clock_lower B v hq.first
  have hz : B ≤ z := Nat.lt_two_pow_self.le.trans hh.1
  have hz' : 2 ≤ z := hb.trans hz
  have hz₀ : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hm : z ≤ z^m := Nat.le_self_pow (by unfold m; omega) z
  obtain ⟨hv,hs⟩ := variable_bound hq v B (by unfold B; omega)
  refine ⟨hz'.trans hm,hv.trans hm,?_,?_⟩
  · have hh' : (2:ℝ)^((v:ℝ)/budget q v) ≤ z :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        ((visits_bound hq v).trans (mul_le_mul_of_nonneg_right
          (show (2:ℝ) ≤ B by exact_mod_cast hb) (by positivity)))).trans hh.2
    have hpoly : 24*K*(budget q v)^2*v + 1 ≤ z^4 := by
      have hk : 24*K+1 ≤ z := (show 24*K+1 ≤ B by unfold B; omega).trans hz
      have hp : 1 ≤ z^2*z := by
        have : 0 < z := by omega
        change 0 < _
        positivity
      calc
        _ ≤ 24*K*z^2*z + 1 := Nat.add_le_add_right
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)) hv) _
        _ ≤ (24*K+1)*z^2*z := by nlinarith
        _ ≤ z*z^2*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
        _ = _ := by ring
    have hp : ((24*K*(budget q v)^2*v + 1 : ℕ) : ℝ) ≤ (z:ℝ)^4 := by exact_mod_cast hpoly
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hp 2) hh' (by positivity)
      (by positivity)).trans
    change _ ≤ ((z^m:ℕ):ℝ)
    rw [Nat.cast_pow,←pow_mul,←pow_succ]
    exact pow_le_pow_right₀ hz₀ (by unfold m; omega)
  · intro n hn
    have ht : (n:ℝ)^ρ ≤ B*((v:ℝ)+1)^τ :=
      (leaf_bound hq hρ K v n hn).trans (mul_le_mul_of_nonneg_right ha (by positivity))
    have hh' : (2:ℝ)^((n:ℝ)^ρ) ≤ z :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht).trans hh.2
    have hc : (C:ℝ) ≤ z := by exact_mod_cast (show C ≤ z by unfold B at hz; omega)
    apply (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hh' d) (by positivity)
      (by positivity)).trans
    change _ ≤ ((z^m:ℕ):ℝ)
    rw [Nat.cast_pow,←pow_succ']
    exact pow_le_pow_right₀ hz₀ (by unfold m; omega)

end SantaClaus.Sparse
