import SantaClaus.Hardness.SparsePowers

/-! One integer bound for all branches of the sparse traversal. -/
noncomputable section
namespace SantaClaus.Sparse

def height (τ : ℝ) (v : ℕ) := ⌈((v:ℝ)+1)^τ⌉₊

def clock (B : ℕ) (τ : ℝ) (v : ℕ) := 2^(B*height τ v)

theorem clock_lower (B v : ℕ) {τ : ℝ} (_ht : 0 < τ) :
    2^B ≤ clock B τ v ∧ (2:ℝ)^(B*((v:ℝ)+1)^τ) ≤ clock B τ v := by
  have h : 0 < height τ v := Nat.ceil_pos.mpr (by positivity)
  constructor
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right B h)
  · unfold clock
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,Nat.cast_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))

theorem variable_bound {ρ τ : ℝ} {q : ℕ} (h : Exponents ρ q τ)
    (v B : ℕ) (hb : 2*q ≤ B) :
    v ≤ clock B τ v ∧ budget q v ≤ clock B τ v := by
  obtain ⟨hs,hv,hu,_⟩ := dyadic h.positive v
  have hs' : (budget q v:ℝ) ≤ ((v:ℝ)+1)^τ :=
    hu.trans (Real.rpow_le_rpow_of_exponent_le (by simp) h.base)
  have hi : budget q v ≤ height τ v := by
    exact (Nat.cast_le (α := ℝ)).mp (hs'.trans (Nat.le_ceil _))
  have hh : (2*budget q v)^q ≤ clock B τ v := by
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : 2*budget q v ≤ 2^(2*budget q v)) q).trans
    rw [←pow_mul,mul_right_comm]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul hb hi)
  exact ⟨(Nat.le_succ v).trans (hv.trans hh),
    (show budget q v ≤ 2*budget q v by omega).trans
      ((Nat.le_self_pow h.positive.ne' _).trans hh)⟩

theorem clock_upper {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)
    (B v L : ℕ) (hl : 0 < L) :
    (clock B τ v:ℝ) ≤ (2:ℝ)^((2*B:ℕ)*(v:ℝ)^τ) * ((L:ℝ)+1)^(2*B) := by
  have hx : (height τ v:ℝ) ≤ 2*(v:ℝ)^τ + 2 := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((v:ℝ)+1)^τ)).le.trans
    by_cases hv : v = 0
    · norm_num [hv,Real.zero_rpow ht.ne']
    have hh : (1:ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv
    have hv' := Real.rpow_le_rpow (by positivity)
      (show (v:ℝ)+1 ≤ 2*v by linarith) ht.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hv'
    have h2 : (2:ℝ)^τ ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu.le
    linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (v:ℝ)^τ)]
  have hL : 2 ≤ (L:ℝ)+1 := by exact_mod_cast (show 2 ≤ L+1 by omega)
  unfold clock
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hL (2*B))
    (by positivity))
  rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg B : (0:ℝ) ≤ B)]

theorem deadline {τ : ℝ} (ht : 0 < τ) (hu : τ < 1) (B m D r : ℕ) :
    ∃ E e : ℕ, ∀ v L : ℕ, 0 < L →
      (D:ℝ)*((L:ℝ) + ↑(clock B τ v ^ m) + 1)^r ≤
        (2:ℝ)^(E*(v:ℝ)^τ) * ((L:ℝ)+1)^e := by
  refine ⟨2*B*m*r,D+(2+2*B*m)*r,?_⟩
  intro v L hl
  have hL : 2 ≤ (L:ℝ)+1 := by exact_mod_cast (show 2 ≤ L+1 by omega)
  have hd : (D:ℝ) ≤ ((L:ℝ)+1)^D :=
    (show (D:ℝ) ≤ 2^D by exact_mod_cast (Nat.lt_two_pow_self.le : D ≤ 2^D)).trans
      (pow_le_pow_left₀ (by norm_num) hL D)
  have hj : 1 ≤ (clock B τ v:ℝ)^m := by
    exact_mod_cast (show 1 ≤ clock B τ v ^ m by change 0 < _; unfold clock; positivity)
  have hb : (L:ℝ) + (clock B τ v:ℝ)^m + 1 ≤ ((L:ℝ)+1)^2 * (clock B τ v:ℝ)^m := by
    have hz := mul_le_mul_of_nonneg_left hj (show 0 ≤ ((L:ℝ)+1)^2-1 by nlinarith)
    nlinarith
  rw [Nat.cast_pow]
  have hs := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (clock_upper ht hu B v L hl) m) (by positivity))
  apply (mul_le_mul hd (pow_le_pow_left₀ (by positivity) hs r) (by positivity)
    (by positivity)).trans_eq
  have hx : ((2*B*m*r:ℕ):ℝ)*(v:ℝ)^τ = ((2*B:ℕ):ℝ)*(v:ℝ)^τ*m*r := by
    push_cast
    ring
  rw [hx,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp only [pow_add,pow_mul,mul_pow]
  ring

end SantaClaus.Sparse
