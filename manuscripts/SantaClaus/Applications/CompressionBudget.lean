import SantaClaus.Applications.CompressionAttempts
import SantaClaus.Applications.CompressionAccess
import SantaClaus.Hardness.RoundedPower
import SantaClaus.Hardness.RateCompiler

/-! The unbounded-width inputs are charged by their original bit lengths.
All lifted queries have the same integral width and row-count budget. -/
noncomputable section
namespace SantaClaus.Compression
open PowerControl RateCompiler PrimeCompression
open scoped Classical

abbrev Listed := {s : Source // s.lists}

def Raw.amount (r : Raw) := r.k*(r.q+1)+1

def Estimate (ε : ℝ) (r : Raw) (m : ℕ) :=
  rate r.amount r.degree ε ≤ m ∧ (m:ℝ) ≤ 4 * rate r.amount r.degree ε

def height (K : ℕ) (r : Raw) (m : ℕ) := K*(r.q+1+m)

def expense (ε : ℝ) (s : Listed) :=
  lg (s.val.bits.length+1) + (1 + rate s.val.x s.val.a ε)

variable {s : Listed} {ε : ℝ} {m K : ℕ}

-- uses: read_spec ListRows.width_le ListMeter.field_width
theorem width_limit (s : Listed) :
    1 ≤ s.val.V ∧ s.val.V ≤ s.val.bits.length+1 := by
  obtain ⟨z,hz⟩ := s
  constructor
  · cases z with
    | sat _ | clique _ | grid _ _ => contradiction
    | sum rs _ | xor rs _ => exact ((ListRows.width_le rs _).mp le_rfl).1
    | subset => exact le_rfl
  change z.V ≤ z.bits.length + 1
  rw [← (read_spec hz).2.1,Raw.V]
  split
  · omega
  · exact (Nat.count_le _).trans (Nat.succ_le_succ (ListMeter.field_width _ _))

-- uses:
theorem power_limit {x y : ℝ} {a : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y ≤ 3*x + 1) (he : 0 < ε) :
    rate y a ε ≤ 4*(1 + rate x a ε) := by
  let t := (a:ℝ)/(a+ε)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hm : y ≤ 4 * max 1 x := by
    linarith [le_max_left (1:ℝ) x,le_max_right (1:ℝ) x]
  have hh : (max 1 x) ^ t ≤ 1 + x ^ t := by
    rcases le_total 1 x with h|h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h,Real.one_rpow]
      exact le_add_of_nonneg_right (by positivity)
  have hc : (4:ℝ)^t ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht').trans_eq (Real.rpow_one _)
  refine (Real.rpow_le_rpow hy hm ht).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul hc hh (by positivity) (by norm_num)

-- uses: width_limit
theorem expense_lower (ε : ℝ) (s : Listed) :
    1 ≤ expense ε s ∧ (s.val.bits.length:ℝ) ≤ (2:ℝ) ^ expense ε s := by
  have hv := (width_limit s).1
  have h₁ : 0 ≤ lg (2*s.val.V) := Real.logb_nonneg (by norm_num) (by
    have : (1:ℝ) ≤ s.val.V := by exact_mod_cast hv
    linarith)
  have h₂ : 0 ≤ rate s.val.x s.val.a ε :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) h₁) _
  have h₃ : 0 ≤ lg (s.val.bits.length+1) := Real.logb_nonneg (by norm_num) (by simp)
  unfold expense
  refine ⟨by linarith,?_⟩
  apply le_trans (b := (2:ℝ)^lg (s.val.bits.length+1))
  · rw [show (2:ℝ)^lg (s.val.bits.length+1) = _ from Real.rpow_logb
      (by norm_num : (0:ℝ)<2) (by norm_num) (by positivity : 0 < (s.val.bits.length:ℝ)+1)]
    linarith
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

-- uses:
theorem expense_exact (ε : ℝ) (s : Listed) (D : ℕ) :
    (2:ℝ) ^ ((D:ℝ) * expense ε s) =
      (s.val.bits.length+1:ℝ)^D * (2:ℝ)^((D:ℝ)*(1 + rate s.val.x s.val.a ε)) := by
  unfold expense
  rw [mul_add,Real.rpow_add (by norm_num),mul_comm (D:ℝ),
    Real.rpow_mul (by norm_num),Real.rpow_natCast]
  congr 2
  exact Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (by positivity)

-- uses: read_spec pad_width power_limit width_limit
theorem height_upper (he : 0 < ε) (hm : Estimate ε (read s.val.bits) m) (K : ℕ) :
    (height K (read s.val.bits) m : ℝ) ≤ (↑(19*K : ℕ) : ℝ) * expense ε s := by
  obtain ⟨hv,hv'⟩ := width_limit s
  obtain ⟨hk,hv'',ha⟩ := read_spec s.property
  have hl : lg (2*s.val.V) ≤ 1 + lg (s.val.bits.length+1) := by
    change Real.logb 2 _ ≤ 1 + Real.logb 2 _
    have hd : 1 + Real.logb 2 (s.val.bits.length+1) =
        Real.logb 2 (2*(s.val.bits.length+1)) := by
      rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_self_eq_one (by norm_num)]
    rw [hd]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hv') (by norm_num))
  have hq : ((read s.val.bits).q:ℝ)+1 ≤ 3 * lg (2*s.val.V) := by
    rw [Raw.q,hv'',Nat.cast_add,Nat.cast_one]
    linarith [(pad_width hv).2]
  have hx : 0 ≤ s.val.x := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hy : ((read s.val.bits).amount:ℝ) ≤ 3*s.val.x+1 := by
    rw [Raw.amount,hk,Source.x]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg s.val.k : (0:ℝ) ≤ s.val.k)]
  have hr := power_limit (a:=s.val.a) hx (Nat.cast_nonneg _) hy he
  have hh := hm.2
  rw [ha] at hh
  have hl' : 0 ≤ lg (s.val.bits.length+1) := Real.logb_nonneg (by norm_num) (by simp)
  have hp : 0 ≤ rate s.val.x s.val.a ε := Real.rpow_nonneg hx _
  unfold height expense
  push_cast
  rw [mul_comm 19 (K:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith

-- uses: query_x
theorem height_lower {r : Raw} {z : Source} (he : 0 < ε) (hm : Estimate ε r m)
    (hz : Padded r.k r.q r.degree z) (K : ℕ) :
    (2:ℝ) ^ (K * bill ε z) ≤ (2:ℝ)^height K r m := by
  obtain ⟨_,hk,hv,ha,_⟩ := hz
  have hl : lg (2*z.V) = ((r.q+1:ℕ):ℝ) := by
    rw [hv,Nat.cast_pow,Nat.cast_ofNat,← pow_succ']
    change Real.logb 2 ((2:ℝ)^(r.q+1)) = _
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [bill,hl,query_x hk hv,ha,height]
  conv_rhs => rw [Nat.cast_mul,Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
  apply add_le_add le_rfl
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ _))
    (by positivity : (0:ℝ) ≤ r.degree/(r.degree+ε))).trans hm.1

end SantaClaus.Compression
