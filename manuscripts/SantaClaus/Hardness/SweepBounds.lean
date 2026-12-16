import SantaClaus.Hardness.SweepRun

/-! Bounds for fixed trials, allowing arbitrary noncomputable prefactors. -/
noncomputable section
namespace SantaClaus.Trial
open Filter

variable (B : Builder) (p : ℕ → ℝ) (e g δ : ℕ → ℕ)

def slope (t : ℕ) :=
  8 * (B.C₀:ℝ) * B.C * ((1 + p (parameter (a := 6) B t)) / t)

theorem slope_limit
    (hp : Tendsto (fun b : ℕ => p b / (b:ℝ)^(1/6:ℝ)) atTop (nhds 0)) :
    Tendsto (slope B p) atTop (nhds 0) := by
  let m := 2*B.C*B.C
  let b (t : ℕ) := m*t^6
  have hm : 0 < m := by have := B.pos; unfold m; positivity
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro t
    exact (Nat.le_self_pow (by decide : 6 ≠ 0) t).trans (Nat.le_mul_of_pos_left _ hm)
  have ht : Tendsto (fun t : ℕ => (1 + p (b t)) / (t:ℝ)) atTop (nhds 0) := by
    have hu := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hv := (hp.comp hb).mul_const ((m:ℝ)^(1/6:ℝ))
    have hh := hu.add hv
    rw [zero_mul,zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hb' : (b t:ℝ)^(1/6:ℝ) = (m:ℝ)^(1/6:ℝ) * t := by
      unfold b
      rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity),
        ←Real.rpow_natCast_mul (by positivity)]
      norm_num
    dsimp only [Function.comp_apply]
    rw [hb',add_div]
    have hne : (m:ℝ)^(1/6:ℝ) ≠ 0 := by positivity
    field_simp
  have hh := ht.const_mul (8*(B.C₀:ℝ)*B.C)
  rw [mul_zero] at hh
  exact hh

theorem cost_bound (t : ℕ) (ht : 1 ≤ t)
    (hp : 0 ≤ p (parameter (a := 6) B t)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : Source) (W k : ℕ), 2 ≤ W → 1 ≤ s.V → s.V ≤ W →
      t ≤ s.k → s.k ≤ k+2 →
      (2:ℝ)^(B.C * (height (a := 6) B e s t:ℝ) * (1+p (parameter (a := 6) B t))) ≤
        (W:ℝ)^(A + slope B p t * k) := by
  let b := parameter (a := 6) B t
  let y := (B.C₀:ℝ)*t^6 + reserve B.C 6 t (e b)
  let u := (B.C:ℝ)*(1+p b)
  have hu : 0 ≤ u := mul_nonneg (by positivity) (add_nonneg zero_le_one hp)
  have hy : 0 ≤ y := by unfold y; positivity
  have hs : 0 ≤ slope B p t := by unfold slope; positivity
  refine ⟨y*u + 2*slope B p t,by positivity,?_⟩
  intro s W k hW hv hv' ht' hk
  have hw : (2:ℝ) ≤ W := by exact_mod_cast hW
  have hl : 1 ≤ lg W := by
    rw [←Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw
  have hlg : lg (2*s.V) ≤ 2*lg W := by
    have hz : 2 * (s.V:ℝ) ≤ (W:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul hw (by exact_mod_cast hv') (by positivity) (by positivity)
    have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<2*s.V) hz
    rw [Real.logb_pow,Nat.cast_ofNat] at hh
    exact hh
  have hk' : (s.k:ℝ) / t ≤ ((k:ℝ)+2)/t :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hH : (height (a := 6) B e s t : ℝ) ≤
      4*B.C₀*(((k:ℝ)+2)/t)*(2*lg W)+y := by
    have hh := (budget_bounds (C₀ := B.C₀) (a := 6) (C := B.C) (e := e b) hv ht ht').2.2
    rw [add_assoc] at hh
    exact hh.trans (add_le_add_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hk' (by positivity)) hlg
      (zero_le_one.trans (roundsLog_bounds hv).1) (by positivity)) _)
  rw [←show (2:ℝ)^lg W = W from
    Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (by positivity : 0 < (W:ℝ))]
  rw [←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_right_comm (B.C:ℝ),mul_comm ((B.C:ℝ)*(1+p b))]
  apply (mul_le_mul_of_nonneg_right hH hu).trans
  have hy' := le_mul_of_one_le_left (mul_nonneg hy hu) hl
  unfold slope
  change _ ≤ lg W * (y*u + 2*(8*B.C₀*B.C*((1+p b)/(t:ℝ))) +
    (8*B.C₀*B.C*((1+p b)/(t:ℝ)))*k)
  unfold u at *
  simp only [div_eq_mul_inv]
  linarith only [hy']

theorem weight_bound (C d t : ℕ) (ht : 1 ≤ t)
    (hp : 0 ≤ p (parameter (a := 6) B t)) :
    ∃ U : ℝ, ∀ (s : Source) (W k L : ℕ), 2 ≤ W → 1 ≤ s.V → s.V ≤ W →
      t ≤ s.k → s.k ≤ k+2 → L ≤ 128*W^2 →
      C * (weight B e g δ p s (t+(L+1)) t)^d ≤
        (W:ℝ)^(U + (d * slope B p t) * k) := by
  obtain ⟨A,hA,h⟩ := cost_bound B p e t ht hp
  let b := parameter (a := 6) B t
  let R : ℕ := t + 132 + δ b + g b
  let D : ℕ := C*R^d
  refine ⟨(D:ℝ)+(A+2)*d,?_⟩
  intro s W k L hW hv hv' ht' hk hl
  let E := A + slope B p t * k
  have hE : 0 ≤ E := by unfold E slope; positivity
  have hw : (2:ℝ) ≤ W := by exact_mod_cast hW
  have hw' : (1:ℝ) ≤ W := by linarith
  have hu : (1:ℝ) ≤ (W:ℝ)^E := Real.one_le_rpow hw' hE
  let Z := (W:ℝ)^E * (W:ℝ)^2
  have hZ : (W:ℝ)^2 ≤ Z := le_mul_of_one_le_left (by positivity) hu
  have hz := (one_le_pow₀ hw').trans hZ
  have hl' : (L:ℝ) ≤ 128*Z := (show (L:ℝ) ≤ 128*(W:ℝ)^2 by exact_mod_cast hl).trans
    (mul_le_mul_of_nonneg_left hZ (by norm_num))
  have hc : cost B.C (height (a := 6) B e s t) (p b) (g b) ≤ ((g b:ℝ)+1)*Z := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (h s W k hW hv hv' ht' hk).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw'))
  have hq : weight B e g δ p s (t+(L+1)) t ≤ R*Z := by
    change ((t+(L+1):ℕ):ℝ)+δ b+1+cost _ _ (p b) (g b) ≤ _
    unfold R
    push_cast
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg t : (0:ℝ) ≤ t) hz,
      le_mul_of_one_le_right (Nat.cast_nonneg (δ b) : (0:ℝ) ≤ δ b) hz]
  have hD : (D:ℝ) ≤ (W:ℝ)^(D:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast ((Nat.lt_two_pow_self : D < 2^D).le.trans (Nat.pow_le_pow_left hW D))
  have hZ' : Z = (W:ℝ)^(E+2) := by
    rw [Real.rpow_add (by positivity : (0:ℝ)<W),Real.rpow_two]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (weight_one _ _ _ _ _ _ _ _)) hq d)
    (Nat.cast_nonneg C : (0:ℝ) ≤ C)).trans
  rw [mul_pow,←mul_assoc,←Nat.cast_pow,←Nat.cast_mul,hZ']
  apply (mul_le_mul_of_nonneg_right hD (by positivity : (0:ℝ) ≤ ((W:ℝ)^(E+2))^d)).trans
  rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_add (by positivity : (0:ℝ)<W)]
  exact le_of_eq (congrArg (fun z : ℝ => (W:ℝ)^z) (by unfold E; ring))

end SantaClaus.Trial
