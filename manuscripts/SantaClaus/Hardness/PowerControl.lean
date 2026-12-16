import SantaClaus.Hardness.Rates
import SantaClaus.Hardness.TrialBudget

/-! Uniform factor margins and the power-law tradeoff for grouped reductions.
The budget comparison holds for every positive instance, using the freedom
to enlarge the leading constant before running the reduction. -/
noncomputable section
namespace SantaClaus.PowerControl
open Filter Topology

def Enough (α : ℕ → ℝ) (C t a : ℕ) (H : ℝ) :=
  ∀ n A : ℕ, 1 ≤ n → 1 ≤ A →
    H ≤ C * lg n → lg n ≤ C * H → H ≤ C * lg A * (t : ℝ)^a → 2 * α n ≤ A

def rate (x : ℝ) (a : ℕ) (ε : ℝ) := x ^ ((a : ℝ) / (a + ε))
def count (x : ℝ) (a : ℕ) (ε : ℝ) := x ^ (ε / (a + ε))

def height (D a k V t : ℕ) := Trial.budget D 0 a k V t 0

variable {α : ℕ → ℝ} {ε x H : ℝ} {C D E t a k V : ℕ}

-- uses:
theorem margin (hf : Factor α) (hC : 0 < C) (ht : 1 ≤ t)
    (h : ∀ n : ℕ, 1 ≤ n → H ≤ C * lg n → lg n ≤ C * H →
      C * lg (2 * α n) * (t : ℝ)^a ≤ H) : Enough α C t a H := by
  intro n A hn hA hl hu hg
  have hp : 0 < 2*α n := mul_pos (by norm_num) (zero_lt_one.trans_le (hf n hn))
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hp (by positivity : 0 < (A : ℝ))).mp
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < C*(t:ℝ)^a)
  have hm := (h n hn hl hu).trans hg
  change (C:ℝ)*lg (2*α n)* (t:ℝ)^a ≤ (C:ℝ)*lg A*(t:ℝ)^a at hm
  change (C:ℝ)*(t:ℝ)^a * lg (2*α n) ≤ (C:ℝ)*(t:ℝ)^a * lg A
  linarith only [hm]

-- uses:
theorem large {N n : ℕ} (hC : 0 < C) (hn : 1 ≤ n) (hN : (C : ℝ)*N ≤ H)
    (hl : H ≤ C * lg n) : N ≤ n := by
  have hh := le_of_mul_le_mul_left (hN.trans hl) (by positivity : (0:ℝ) < C)
  have h : (2:ℝ)^N ≤ n := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity : 0 < (n:ℝ))).mp hh
  exact Nat.lt_two_pow_self.le.trans (by exact_mod_cast h)

-- uses:
theorem factor (hf : Factor α) (he : ε ≤ 1) (ha : PowerFactor α ε) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ ∀ n : ℕ, N ≤ n → lg (2 * α n) ≤ K * lg n ^ (1-ε) := by
  obtain ⟨K,hK,hf'⟩ := ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf'
  refine ⟨K+1,max 2 N,by positivity,?_⟩
  intro n hn
  have hn' := (le_max_left _ _).trans hn
  have hp : 0 < α n := zero_lt_one.trans_le (hf n (by omega))
  have hlog : 1 ≤ lg n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr
      (by exact_mod_cast hn')
  have hh := Real.one_le_rpow hlog (sub_nonneg.mpr he)
  have h' := hN n ((le_max_right _ _).trans hn)
  change lg (α n) ≤ K * lg n ^ (1-ε) at h'
  rw [show lg (2*α n) = 1 + lg (α n) by
    change Real.logb 2 (2 * α n) = 1 + Real.logb 2 (α n)
    rw [Real.logb_mul (by norm_num) hp.ne', Real.logb_self_eq_one (by norm_num)]]
  linarith

-- uses: margin large factor
theorem sufficient (hf : Factor α) (_hε : 0 < ε) (he : ε ≤ 1) (ha : PowerFactor α ε)
    (hC : 0 < C) : ∃ E : ℕ, 0 < E ∧ ∀ (t a : ℕ) (H : ℝ), 1 ≤ t → 1 ≤ H →
    E * (t : ℝ)^a ≤ H^ε → Enough α C t a H := by
  obtain ⟨K,N,hK,hN⟩ := factor hf he ha
  obtain ⟨E,hE⟩ := exists_nat_gt ((C:ℝ)*K*C^(1-ε))
  let F := E+C*N+1
  refine ⟨F,Nat.succ_pos _,?_⟩
  intro t a H ht hH hpay
  apply margin hf hC ht
  intro n hn hl hu
  have ht' : 1 ≤ (t:ℝ)^a := one_le_pow₀ (by exact_mod_cast ht)
  have hF : (F:ℝ) ≤ H := calc
    _ ≤ F * (t:ℝ)^a := le_mul_of_one_le_right (by positivity) ht'
    _ ≤ H^ε := hpay
    _ ≤ H := (Real.rpow_le_rpow_of_exponent_le hH he).trans_eq (Real.rpow_one _)
  have hN' : (C:ℝ)*N ≤ H := by
    exact le_trans (b := (F:ℝ)) (by exact_mod_cast (show C*N ≤ F by unfold F; omega)) hF
  have hn' := large hC hn hN' hl
  have hlog : 0 ≤ lg n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hfac := (hN n hn').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hlog hu (sub_nonneg.mpr he)) hK.le)
  have h₀ : 0 < H := zero_lt_one.trans_le hH
  rw [Real.mul_rpow (by positivity) h₀.le] at hfac
  have hcoef : (C:ℝ)*K*C^(1-ε) ≤ F :=
    hE.le.trans (Nat.cast_le.mpr (show E ≤ F by unfold F;omega))
  calc
    _ ≤ C * (K * (C^(1-ε)*H^(1-ε))) * (t:ℝ)^a := by gcongr
    _ = ((C:ℝ)*K*C^(1-ε)*(t:ℝ)^a)*H^(1-ε) := by ring
    _ ≤ H^ε * H^(1-ε) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans hpay) (by positivity)
    _ = H := by rw [← Real.rpow_add h₀,add_sub_cancel,Real.rpow_one]

-- uses:
theorem split (hx : 1 ≤ x) (ha : 1 ≤ a) (hε : 0 < ε) :
    1 ≤ count x a ε ∧ 1 ≤ rate x a ε ∧ count x a ε * rate x a ε = x ∧
      count x a ε ^ a = rate x a ε ^ ε := by
  have hx' := zero_lt_one.trans_le hx
  have ha' : 0 < (a : ℝ) := by positivity
  unfold count rate
  refine ⟨Real.one_le_rpow hx (by positivity),Real.one_le_rpow hx (by positivity),?_,?_⟩
  · rw [← Real.rpow_add hx',←add_div,add_comm,div_self (by positivity),Real.rpow_one]
  · rw [← Real.rpow_natCast,← Real.rpow_mul hx'.le,← Real.rpow_mul hx'.le]
    congr 1
    ring

-- uses:
theorem constant (E C₀ : ℕ) (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ C₀ ≤ D ∧ (E : ℝ)*4^7 ≤ (D : ℝ)^ε := by
  obtain ⟨D,hD⟩ := exists_nat_gt (((E : ℝ)*4^7)^ε⁻¹)
  refine ⟨max 1 (max C₀ D),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  have h : (D:ℝ) ≤ (max 1 (max C₀ D) : ℕ) :=
    Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  exact (Real.rpow_inv_rpow (by positivity : 0 ≤ (E:ℝ)*4^7) hε.ne').symm.le.trans
    (Real.rpow_le_rpow (by positivity) (hD.le.trans h) hε.le)

-- uses: split
theorem pay (hx : 1 ≤ x) (ha : 1 ≤ a) (ha' : a ≤ 6) (hε : 0 < ε) (he : ε ≤ 1)
    (ht : 1 ≤ t) (hu : (t : ℝ) ≤ 4 * count x a ε) (hd : (E : ℝ)*4^7 ≤ (D : ℝ)^ε)
    (hl : D * (x / t) ≤ H) : E * (t : ℝ)^a ≤ H^ε := by
  obtain ⟨_,hr,hx',hs⟩ := split hx ha hε
  let R := rate x a ε
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have h₁ : D * R ≤ 4 * H := by
    have hh : R ≤ 4 * (x / t) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < t)]
      have := mul_le_mul_of_nonneg_right hu hr'.le
      change count x a ε * R = x at hx'
      linarith
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg D : (0:ℝ) ≤ D), hl]
  have h₀ : 0 ≤ H := by linarith only [h₁,mul_nonneg (Nat.cast_nonneg D) hr'.le]
  have h₂ : (D:ℝ)^ε*R^ε ≤ 4*H^ε := by
    rw [← Real.mul_rpow (by positivity) hr'.le]
    apply (Real.rpow_le_rpow (by positivity) h₁ hε.le).trans
    rw [Real.mul_rpow (by norm_num) h₀]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) he).trans_eq
        (Real.rpow_one _)) (by positivity)
  have h₃ : (t:ℝ)^a ≤ 4^6 * R^ε := by
    apply (pow_le_pow_left₀ (by positivity) hu a).trans
    rw [mul_pow,hs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ha') (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hd (show 0 ≤ R^ε by positivity)
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg E : (0:ℝ) ≤ E)]

-- uses: Trial.budget_bounds
theorem height_bounds (hV : 1 ≤ V) (ht : 1 ≤ t) (hk : t ≤ k) :
    (D : ℝ) * max ((k : ℝ) * lg (2*V) / t) ((t : ℝ)^a) ≤ height D a k V t ∧
      (height D a k V t : ℝ) ≤ 4*D*((k : ℝ) * lg (2*V) / t) + D*(t : ℝ)^a := by
  obtain ⟨hl,_,hu⟩ := Trial.budget_bounds (C₀ := D) (C := 0) (a := a) (e := 0) hV ht hk
  refine ⟨hl,?_⟩
  simp only [Trial.reserve,mul_zero,zero_mul,Nat.cast_zero,add_zero] at hu
  exact hu.trans_eq (by ring)

-- uses: split
theorem power_upper (hx : 1 ≤ x) (ha : 1 ≤ a) (ha' : a ≤ 6) (hε : 0 < ε) (he : ε ≤ 1)
    (hu : (t : ℝ) ≤ 4 * count x a ε) : (t : ℝ)^a ≤ 4^6 * rate x a ε := by
  obtain ⟨_,hr,_,hs⟩ := split hx ha hε
  apply (pow_le_pow_left₀ (by positivity) hu a).trans
  rw [mul_pow,hs]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ha')
    ((Real.rpow_le_rpow_of_exponent_le hr he).trans_eq (Real.rpow_one _))
    (Real.rpow_nonneg (zero_le_one.trans hr) _) (by norm_num)

-- uses: split height_bounds power_upper roundsLog_bounds
theorem height_upper (hV : 1 ≤ V) (ht : 1 ≤ t) (hk : t ≤ k)
    (ha : 1 ≤ a) (ha' : a ≤ 6) (hε : 0 < ε) (he : ε ≤ 1)
    (hu : (t : ℝ) ≤ 4 * count x a ε) (hl : t = k ∨ count x a ε ≤ 2*t)
    (hx : x = (k : ℝ) * lg (2*V)) :
    (height D a k V t : ℝ) ≤ (5000*D : ℕ) * (rate x a ε + lg (2*V)) := by
  have hv := (roundsLog_bounds hV).1
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (ht.trans hk)
  have hx' : 1 ≤ x := (one_le_mul_of_one_le_of_one_le hk' hv).trans_eq hx.symm
  obtain ⟨_,hr,hp,_⟩ := split hx' ha hε
  have hr₀ := zero_le_one.trans hr
  have hv₀ := zero_le_one.trans hv
  have hT : 0 < (t:ℝ) := by positivity
  have hq : x / t ≤ 2 * rate x a ε + lg (2*V) := by
    rw [div_le_iff₀ hT]
    rcases hl with h | h
    · rw [h,add_mul]
      linarith only [hx,mul_nonneg hr₀ (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    · have h₁ := mul_le_mul_of_nonneg_right h hr₀
      linarith only [h₁,hp,mul_nonneg hv₀ hT.le]
  have ht' := power_upper hx' ha ha' hε he hu
  have hb := (height_bounds (D := D) (a := a) hV ht hk).2
  rw [← hx] at hb
  push_cast
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  linarith only [hb,mul_le_mul_of_nonneg_left hq hD,mul_le_mul_of_nonneg_left ht' hD,
    mul_nonneg hD hr₀,mul_nonneg hD hv₀]

end SantaClaus.PowerControl
