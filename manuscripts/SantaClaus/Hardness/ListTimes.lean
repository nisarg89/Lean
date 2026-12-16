import SantaClaus.Hardness.ListScale

/-! Convert one uniform exponential budget into the two public list bounds.
The second statement separates the dependence on the number of lists. -/
noncomputable section
namespace SantaClaus.ListTimes
open RateCompiler PowerControl ListScale

variable {s : Source} {ε x y : ℝ} {a C : ℕ} {M : Machine}

-- uses: Runs.mono
theorem extend {w : Word} {P : Prop} (h : Decision M w P x) (hle : x ≤ y) :
    Decision M w P y := by
  obtain ⟨b,hb,h'⟩ := h
  exact ⟨b,hb.mono hle,h'⟩

-- uses:
theorem split (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 1 ≤ a) (hε : 0 < ε) :
    rate (x*y) a ε ≤ max y (x ^ ((a:ℝ)/ε)) := by
  let z := max y (x^((a:ℝ)/ε))
  have hz : 1 ≤ z := hy.trans (le_max_left _ _)
  have hp := zero_lt_one.trans_le hz
  have ha' : (0:ℝ) < a := by positivity
  have h : x ≤ z^(ε/(a:ℝ)) := by
    have hpow : x^((a:ℝ)/ε) ≤ z := le_max_right _ _
    have hh := Real.rpow_le_rpow (by have := zero_le_one.trans hx; positivity) hpow
      (show 0 ≤ ε/(a:ℝ) by positivity)
    rw [← Real.rpow_mul (zero_le_one.trans hx),show (a:ℝ)/ε*(ε/(a:ℝ)) = 1 by field_simp,
      Real.rpow_one] at hh
    exact hh
  have hxy := mul_le_mul h (show y ≤ z from le_max_left _ _) (zero_le_one.trans hy)
    (by positivity)
  have hpow : z^(ε/(a:ℝ))*z = z^(ε/(a:ℝ)+1) := by
    rw [Real.rpow_add hp,Real.rpow_one]
  rw [hpow] at hxy
  apply (Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hx) (zero_le_one.trans hy))
    hxy (show 0 ≤ (a:ℝ)/(a+ε) by positivity)).trans
  rw [← Real.rpow_mul hp.le,show (ε/(a:ℝ)+1)*((a:ℝ)/(a+ε)) = 1 by field_simp; ring,
    Real.rpow_one]

-- uses:
theorem convert (hv : 1 ≤ s.V)
    (hle : expense ε s ≤ 4 * (lg s.V + x)) :
    (2:ℝ)^(C * expense ε s) ≤ (s.V:ℝ)^(4*C) * (2:ℝ)^(((4*C:ℕ):ℝ)*x) := by
  have h : (s.V:ℝ) = (2:ℝ)^lg s.V :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
  calc
    _ ≤ (2:ℝ)^(((4*C:ℕ):ℝ)*(lg s.V+x)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg C : (0:ℝ) ≤ C)]
    _ = _ := by
      rw [mul_add,Real.rpow_add (by norm_num),mul_comm _ (lg s.V),
        Real.rpow_mul_natCast (by norm_num),← h]

-- uses: ListScale.positive ListScale.lower split convert extend RateCompiler.degree
theorem both (hε : 0 < ε) (hk : 1 ≤ s.k) (hv : 1 ≤ s.V)
    (h : Decision M s.bits s.yes ((2:ℝ)^(C * expense ε s))) :
    Decision M s.bits s.yes ((s.V:ℝ)^(4*C) * (2:ℝ)^(((4*C:ℕ):ℝ)*rate s.x s.a ε)) ∧
    Decision M s.bits s.yes ((s.V:ℝ)^(4*C) * (2:ℝ)^(((4*C:ℕ):ℝ)*(s.k:ℝ)^((s.a:ℝ)/ε))) := by
  have hk' : (1:ℝ) ≤ s.k := by exact_mod_cast hk
  have hl : 0 ≤ lg s.V := Real.logb_nonneg (by norm_num) (by exact_mod_cast hv)
  have hl' : lg (2*s.V) = 1 + lg s.V := by
    change Real.logb 2 (2*s.V) = 1 + Real.logb 2 s.V
    rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_self_eq_one (by norm_num)]
  obtain ⟨hV,hr,_⟩ := ListScale.lower hε hv
  rw [max_eq_right (RateCompiler.size hk hv)] at hr
  have hpow : 1 ≤ (s.k:ℝ)^((s.a:ℝ)/ε) := Real.one_le_rpow hk' (by positivity)
  have hs := split hk' hV (RateCompiler.degree s).1 hε
  change rate s.x s.a ε ≤ _ at hs
  constructor
  · apply extend h (convert hv ?_)
    rw [ListScale.positive hk hv,bill]
    linarith
  · apply extend h (convert hv ?_)
    rw [ListScale.positive hk hv,bill]
    rcases le_total (lg (2*s.V)) ((s.k:ℝ)^((s.a:ℝ)/ε)) with hh|hh
    · rw [max_eq_right hh] at hs
      linarith
    · rw [max_eq_left hh] at hs
      linarith

-- uses: extend
theorem subset {xs : List ℤ} {u : ℤ} (hε : 0 < ε)
    (h : Decision M (Source.subset xs u).bits (Source.subset xs u).yes
      ((2:ℝ)^(C * expense ε (.subset xs u)))) :
    Decision M (Source.subset xs u).bits (Source.subset xs u).yes
      ((2:ℝ)^(((4*C:ℕ):ℝ)*((xs.length:ℝ)+1)^(6/(6+ε)))) := by
  have h₂ : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hp : 0 ≤ 6/(6+ε) := by positivity
  have hx : 1 ≤ (xs.length:ℝ)+1 := by simp
  have hR := Real.one_le_rpow hx hp
  have h₁ : max 1 (xs.length:ℝ) ≤ (xs.length:ℝ)+1 := by
    exact max_le hx (by linarith)
  have hh := Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) h₁ hp
  apply extend h (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simp only [expense,Source.V,Source.x,Source.k,Source.a,rate,Nat.cast_one,
    Nat.cast_ofNat,mul_one,h₂,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg C : (0:ℝ) ≤ C),
    mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg C : (0:ℝ) ≤ C),
    Nat.cast_nonneg (α := ℝ) C]

-- uses:
theorem grid (k : ℕ) (hk : 1 ≤ k) (C : ℕ) :
    ((k*k:ℕ):ℝ)^C * (2:ℝ)^((C:ℝ)*rate ((k:ℝ)*lg (2*(k*k:ℕ))) 6 1) ≤
      (2:ℝ)^(((12*C:ℕ):ℝ)*((k:ℝ)*lg (2*k))^(6/7:ℝ)) := by
  let z := (k:ℝ)*lg (2*k)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := (roundsLog_bounds hk).1
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hk' h₁
  have hkz : (k:ℝ) ≤ z := le_mul_of_one_le_right (by positivity) h₁
  have hk₀ : 0 < (k:ℝ) := by positivity
  have hz₀ := zero_lt_one.trans_le hz
  have hl : lg ((k:ℝ)*k) ≤ 8*z^(6/7:ℝ) := by
    have hl₁ := Real.log_natCast_le_rpow_div k (by norm_num : (0:ℝ)<1/2)
    have hl₂ := Real.rpow_le_rpow hk₀.le hkz (by norm_num : (0:ℝ) ≤ 1/2)
    have hl₃ := Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (1/2:ℝ) ≤ 6/7)
    change Real.logb 2 ((k:ℝ)*k) ≤ 8*z^(6/7:ℝ)
    rw [Real.logb_mul hk₀.ne' hk₀.ne',Real.logb,← add_div,
      div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)]
    linarith only [hl₁,hl₂,hl₃,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (show 0 ≤ z^(6/7:ℝ) by positivity)]
  have hm : rate ((k:ℝ)*lg (2*(k*k:ℕ))) 6 1 ≤ 2*z^(6/7:ℝ) := by
    have he : lg (2*(k*k:ℕ)) ≤ 2*lg (2*k) := by
      change Real.logb 2 (2*(k*k:ℕ)) ≤ 2*Real.logb 2 (2*k)
      push_cast
      rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_mul hk₀.ne' hk₀.ne',
        Real.logb_mul (by norm_num) hk₀.ne',Real.logb_self_eq_one (by norm_num)]
      linarith
    have hz' : (k:ℝ)*lg (2*(k*k:ℕ)) ≤ 2*z := by
      unfold z
      linarith only [mul_le_mul_of_nonneg_left he hk₀.le]
    have hv := (roundsLog_bounds (Nat.mul_pos hk hk)).1
    have h₀ := mul_nonneg hk₀.le (zero_le_one.trans hv)
    have h := Real.rpow_le_rpow h₀ hz' (by norm_num : (0:ℝ) ≤ 6/7)
    rw [Real.mul_rpow (by norm_num) hz₀.le] at h
    rw [rate,Nat.cast_ofNat,show (6:ℝ)+1 = 7 by norm_num]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (6/7:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity))
  have hC := Nat.cast_nonneg (α := ℝ) C
  have hh : ((k*k:ℕ):ℝ)^C = (2:ℝ)^((C:ℝ)*lg ((k:ℝ)*k)) := by
    rw [mul_comm (C:ℝ),Real.rpow_mul_natCast (by norm_num)]
    change ((k*k:ℕ):ℝ)^C = ((2:ℝ)^Real.logb 2 ((k:ℝ)*k))^C
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),Nat.cast_mul]
  rw [hh,← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [show ((12*C:ℕ):ℝ) = 12*(C:ℝ) by push_cast; rfl]
  change _ ≤ 12*(C:ℝ)*z^(6/7:ℝ)
  linarith only [mul_le_mul_of_nonneg_left hl hC,mul_le_mul_of_nonneg_left hm hC,
    mul_nonneg hC (show 0 ≤ z^(6/7:ℝ) by positivity)]

end SantaClaus.ListTimes
