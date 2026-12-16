import SantaClaus.Hardness.TrialFamily
import SantaClaus.Hardness.SATScale

/-! Exact exponent arithmetic for the seventh-root SAT trial. -/
noncomputable section
namespace SantaClaus.Trial

def groups (n : ℕ) := ⌈(n:ℝ)^(1/7:ℝ)⌉₊

theorem groups_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ groups n ∧ groups n ≤ n ∧
      (n:ℝ)^(1/7:ℝ) ≤ groups n ∧ (groups n:ℝ) ≤ 2*(n:ℝ)^(1/7:ℝ) := by
  have hr := Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n)
    (by norm_num : (0:ℝ) ≤ 1/7)
  have hle := (depth_root_le_iff n 7 n (by decide)).mpr (Nat.le_self_pow (by decide) n)
  norm_num at hle
  have h₁ := Nat.le_ceil ((n:ℝ)^(1/7:ℝ))
  exact ⟨by exact_mod_cast hr.trans h₁,Nat.ceil_le.mpr hle,h₁,by
    unfold groups
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hr)]⟩

def coeff (C : ℕ) := 2 * (C:ℝ) * C * 8

def satPrice (C₀ C D : ℕ) :=
  4*(C₀:ℝ) + 64*C₀ + 2*C*8*(D*coeff C + 1)

theorem groups_price (C₀ C D n : ℕ) (hn : 1 ≤ n) :
    let t := groups n
    let b := accuracy C 3 t
    let r := (n:ℝ)^(1/7:ℝ)
    (b:ℝ) ≤ coeff C * r^3 ∧
      (budget C₀ C 3 n 1 t (D*b):ℝ) ≤ satPrice C₀ C D * r^6 := by
  let t := groups n
  let b := accuracy C 3 t
  let r := (n:ℝ)^(1/7:ℝ)
  obtain ⟨ht,hk,hlo,hhi⟩ := groups_bounds _ hn
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hn' : (n : ℝ) = r^7 := by
    unfold r
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hratio : (n:ℝ)/(t:ℝ) ≤ r^6 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < t),hn',pow_succ]
    exact mul_le_mul_of_nonneg_left hlo (by positivity)
  have h₃ : (t:ℝ)^3 ≤ 8*r^3 := by
    simpa only [mul_pow,show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀
      (by positivity : (0:ℝ) ≤ t) hhi 3
  have hB : (b:ℝ) ≤ coeff C * r^3 := by
    unfold b accuracy coeff
    push_cast
    rw [mul_assoc _ 8]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have hB' : ((D*b:ℕ):ℝ)+1 ≤ (D*coeff C+1)*r^3 := by
    rw [Nat.cast_mul,add_mul,one_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) (one_le_pow₀ hr)
  have hres : (reserve C 3 t (D*b):ℝ) ≤ 2*C*8*(D*coeff C+1)*r^6 := by
    unfold reserve
    push_cast at hB' ⊢
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₃
      (by positivity : (0:ℝ) ≤ 2*C)) hB' (by positivity) (by positivity)).trans_eq ?_
    ring
  obtain ⟨_,_,hu⟩ := budget_bounds (C₀ := C₀) (C := C) (a := 3)
    (e := D*b) (V := 1) le_rfl ht hk
  have hl : lg (2 * ((1:ℕ):ℝ)) = 1 := by
    norm_num
    exact Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)
  rw [hl,mul_one] at hu
  have ht₆ : (t:ℝ)^6 ≤ 64*r^6 := by
    simpa only [mul_pow,show (2:ℝ)^6 = 64 by norm_num] using pow_le_pow_left₀
      (by positivity : (0:ℝ) ≤ t) hhi 6
  refine ⟨hB,hu.trans ?_⟩
  unfold satPrice
  linarith [mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg C₀ : (0:ℝ) ≤ C₀),
    mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by exact_mod_cast ht : (1:ℝ) ≤ t) (by decide : 3 ≤ 6)).trans ht₆)
      (Nat.cast_nonneg C₀ : (0:ℝ) ≤ C₀)]

theorem rate_split (n : ℕ) (γ : ℝ) :
    let r := ((max 1 n:ℕ):ℝ)^(1/7:ℝ)
    rate ((6+3*γ)/7) n = r^6 * (r^3)^γ := by
  dsimp only [rate]
  rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_mul (by positivity),←Real.rpow_add (by positivity)]
  congr 1
  push_cast
  ring

def satCoefficient (C₀ C D : ℕ) (γ : ℝ) :=
  (D:ℝ)*coeff C + 1 + C * satPrice C₀ C D * (1+D*(coeff C)^γ)

theorem trial_estimate (C₀ C D n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    {g : ℕ → ℕ} {p : ℕ → ℝ} (hC : 0 < C)
    (hp : ∀ b, 0 < b → 0 ≤ p b)
    (hb : ∀ b, 0 < b → g b ≤ 2^(D*b) ∧ p b ≤ D*(b:ℝ)^γ) :
    let N := max 1 n
    let t := groups N
    let b := accuracy C 3 t
    let H := budget C₀ C 3 N 1 t (D*b)
    cost C H (p b) (g b) ≤ (2:ℝ) ^ (satCoefficient C₀ C D γ * rate ((6+3*γ)/7) n) := by
  let N := max 1 n
  let t := groups N
  let b := accuracy C 3 t
  let H := budget C₀ C 3 N 1 t (D*b)
  let r := (N:ℝ)^(1/7:ℝ)
  let z := (r^3)^γ
  let E := r^6 * z
  have hN : 1 ≤ N := le_max_left _ _
  have ht : 1 ≤ t := (groups_bounds _ hN).1
  have hpos : 0 < b := accuracy_pos hC ht
  obtain ⟨hg,hp'⟩ := hb b hpos
  obtain ⟨hB,hH⟩ := groups_price C₀ C D N hN
  have hr : (1:ℝ) ≤ r := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hz : 1 ≤ z := Real.one_le_rpow (one_le_pow₀ hr) hγ
  have hlow : r^3 ≤ E := (pow_le_pow_right₀ hr (by decide : 3 ≤ 6)).trans
    (le_mul_of_one_le_right (by positivity) hz)
  have hh : 1 + p b ≤ (1+D*(coeff C)^γ)*z := by
    rw [add_mul,one_mul,mul_assoc]
    apply add_le_add hz
    refine hp'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (coeff C)^γ * z = (coeff C * r^3)^γ from
      (Real.mul_rpow (by unfold coeff; positivity) (by positivity)).symm]
    exact Real.rpow_le_rpow (by positivity) hB hγ
  have hpay : (D:ℝ)*b + 1 ≤ (D*coeff C+1)*E := by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB.trans
      (mul_le_mul_of_nonneg_left hlow (by unfold coeff; positivity))) (by positivity))
      ((one_le_pow₀ hr).trans hlow)
  have hwork : (C:ℝ)*H*(1+p b) ≤ C*satPrice C₀ C D*(1+D*(coeff C)^γ)*E := by
    have h₀ : 0 ≤ 1+p b := add_nonneg zero_le_one (hp b hpos)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg C : (0:ℝ) ≤ C))
      hh h₀ (by unfold satPrice coeff; positivity)).trans_eq ?_
    unfold E r
    ring
  have hg' : (g b : ℝ)+1 ≤ (2:ℝ)^((D:ℝ)*b+1) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,← Nat.cast_mul,
      Real.rpow_natCast,mul_two]
    exact add_le_add (by exact_mod_cast hg) (one_le_pow₀ (by norm_num))
  change cost C H (p b) (g b) ≤ _
  unfold cost
  apply (mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤
    (2:ℝ)^(C*(H:ℝ)*(1+p b)))).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),rate_split]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold satCoefficient
  rw [add_mul]
  exact add_le_add hpay hwork

end SantaClaus.Trial
