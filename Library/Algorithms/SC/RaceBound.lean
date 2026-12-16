import Mathlib

/-! Polynomial potential for a randomized search with recurring useful trials. -/
namespace SantaClaus
noncomputable section

def stagePrice (A d L s : ℕ) : ℕ := A * (L+s+2)^d
def raceCap (A d L t b : ℕ) : ℝ := 2 * (A:ℝ) * (L+(b:ℝ)+t+3)^(2*(d+1))
def racePotential (A d L t b s : ℕ) : ℝ :=
  ((Nat.pair b t + 1 - s : ℕ) : ℝ) * (2 * (stagePrice A d L (Nat.pair b t) : ℝ)) +
    raceCap A d L t b

def raceIndex (t m : ℕ) : ℕ → ℕ
  | 0 => m
  | s+1 =>
    let b := raceIndex t m s
    if s = Nat.pair b t then b+1 else b

def raceStart (d t : ℕ) (T : ℝ) := t + ⌈12 * 2^(2*(d+1)) * T⌉₊ + 1
def raceScale (A d : ℕ) := 4*A*(12*2^(2*(d+1)) + 6)^(2*(d+1)) + 2

variable {A d L t b m s : ℕ} {T p : ℝ}

theorem stagePrice_mono (A d L : ℕ) : Monotone (stagePrice A d L) := by
  intro i j h
  unfold stagePrice
  gcongr

theorem raceIndex_bound (t m s : ℕ) :
    m ≤ raceIndex t m s ∧ s ≤ Nat.pair (raceIndex t m s) t := by
  induction s with
  | zero => simp [raceIndex]
  | succ s ih =>
    rw [raceIndex]
    split
    · rename_i h
      exact ⟨ih.1.trans (Nat.le_succ _), lt_of_eq_of_lt h (Nat.pair_lt_pair_left t (Nat.lt_succ_self _))⟩
    · exact ⟨ih.1,by omega⟩

theorem racePotential_nonneg (A d L t b s : ℕ) : 0 ≤ racePotential A d L t b s := by
  unfold racePotential raceCap
  positivity

theorem racePotential_bound (A d L t b s : ℕ) :
    racePotential A d L t b s ≤ 2 * raceCap A d L t b := by
  let j := Nat.pair b t
  have hh : L+j+2 ≤ (L+b+t+3)^2 := by
    have hw := Nat.pair_lt_max_add_one_sq b t
    unfold j
    rcases le_total b t with h|h
    · rw [max_eq_right h] at hw
      nlinarith
    · rw [max_eq_left h] at hw
      nlinarith
  have ha : ((j+1-s:ℕ):ℝ) ≤ (L+(b:ℝ)+t+3)^2 := by
    exact_mod_cast (show j+1-s ≤ L+j+2 by omega).trans hh
  have hb : (L+(j:ℝ)+2)^d ≤ ((L+(b:ℝ)+t+3)^2)^d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) d
  rw [racePotential,two_mul (raceCap A d L t b)]
  apply add_le_add_left
  unfold stagePrice raceCap
  push_cast
  calc
    _ ≤ (L+(b:ℝ)+t+3)^2 * (2 * ((A:ℝ) * ((L+(b:ℝ)+t+3)^2)^d)) :=
      mul_le_mul ha (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
        (Nat.cast_nonneg _)) (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [pow_mul,pow_succ]; ring

theorem raceCap_succ (A d L t b : ℕ) :
    raceCap A d L t (b+1) ≤ 2^(2*(d+1)) * raceCap A d L t b := by
  unfold raceCap
  push_cast
  have hu : L+((b:ℝ)+1)+t+3 ≤ 2*(L+(b:ℝ)+t+3) := by
    linarith [Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) t]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _)
    (by positivity)).trans (le_of_eq (by rw [mul_pow]; ring))

theorem raceStart_bound (d t : ℕ) (hT : 0 ≤ T) (hb : raceStart d t T ≤ b) :
    t ≤ b ∧ T ≤ b ∧ 12 * 2^(2*(d+1)) * T ≤ (b:ℝ) := by
  unfold raceStart at hb
  have h : 12 * 2^(2*(d+1)) * T ≤ (b:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈12 * 2^(2*(d+1)) * T⌉₊ ≤ b by omega))
  have hw : (1:ℝ) ≤ 2^(2*(d+1)) := one_le_pow₀ (by norm_num)
  exact ⟨by omega, (le_mul_of_one_le_left hT (by linarith : (1:ℝ) ≤ 12 * 2^(2*(d+1)))).trans h,h⟩

-- uses: racePotential_nonneg stagePrice_mono
theorem raceInterior (hs : s < Nat.pair b t) (hp : p ≤ 1) :
    2 * (stagePrice A d L s : ℝ) + p * racePotential A d L t b (s+1) ≤
      racePotential A d L t b s := by
  have hm : (stagePrice A d L s : ℝ) ≤ (stagePrice A d L (Nat.pair b t) : ℝ) := by
    exact_mod_cast stagePrice_mono A d L hs.le
  have hg : Nat.pair b t+1-s = Nat.pair b t+1-(s+1)+1 := by omega
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
    (mul_le_of_le_one_left (racePotential_nonneg ..) hp)).trans (le_of_eq ?_)
  rw [racePotential,racePotential,hg,Nat.cast_add,Nat.cast_one]
  ring

-- uses: racePotential_bound raceCap_succ
theorem raceBoundary (hb : 12 * 2^(2*(d+1)) * T ≤ (b:ℝ)) (hp : 0 ≤ p)
    (hq : ((Nat.pair b t:ℝ)+2) * p ≤ 6*T) :
    2 * (stagePrice A d L (Nat.pair b t) : ℝ) +
      p * racePotential A d L t (b+1) (Nat.pair b t+1) ≤
        racePotential A d L t b (Nat.pair b t) := by
  let D := 2*(d+1)
  have hx : p * (2 * 2^D) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Nat.pair b t+2)
    rw [← mul_assoc,mul_one]
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
    have ha : (b:ℝ) ≤ Nat.pair b t := by exact_mod_cast Nat.left_le_pair b t
    unfold D
    linarith
  have hc := raceCap_succ A d L t b
  have hcap : 0 ≤ raceCap A d L t b := by unfold raceCap; positivity
  have hg : p * racePotential A d L t (b+1) (Nat.pair b t+1) ≤ raceCap A d L t b := by
    calc
      _ ≤ p * (2 * (2^D * raceCap A d L t b)) :=
        mul_le_mul_of_nonneg_left ((racePotential_bound ..).trans
          (mul_le_mul_of_nonneg_left hc (by norm_num))) hp
      _ = (p * (2 * 2^D)) * raceCap A d L t b := by ring
      _ ≤ _ := mul_le_of_le_one_left hcap hx
  conv_rhs => rw [racePotential,Nat.add_sub_cancel_left,Nat.cast_one,one_mul]
  exact add_le_add le_rfl hg

-- uses: racePotential_bound
theorem raceStart_price (A d L t : ℕ) (hT : 0 ≤ T) :
    2 + racePotential A d L t (raceStart d t T) 0 ≤
      (raceScale A d : ℝ) * (L+(t:ℝ)+T+1)^(2*(d+1)) := by
  let D := 2*(d+1)
  let K : ℝ := 12 * 2^D + 6
  let U : ℝ := L + (t:ℝ) + T + 1
  have hU : 1 ≤ U := by unfold U; linarith [Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) t]
  have hN := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 12 * 2^D * T)
  have hu : L + (raceStart d t T : ℝ) + t + 3 ≤ K * U := by
    unfold raceStart K U
    push_cast
    unfold D at *
    linarith [show (0:ℝ) ≤ 2^(2*(d+1)) * L by positivity,
      show (0:ℝ) ≤ 2^(2*(d+1)) * t by positivity,show (0:ℝ) ≤ 2^(2*(d+1)) by positivity,
      Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) t]
  refine (add_le_add le_rfl (racePotential_bound ..)).trans ?_
  unfold raceCap
  calc
    _ ≤ 2*U^D + 2*(2*(A:ℝ)*(K*U)^D) :=
      add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hU))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hu _) (by positivity)) (by norm_num))
    _ = _ := by
      rw [mul_pow K]
      unfold K D U raceScale
      push_cast
      ring

-- uses: raceStart_price raceIndex_bound raceStart_bound racePotential_nonneg raceInterior raceBoundary
theorem raceCost (A d L t : ℕ) (p : ℕ → ℝ) (hT : 0 ≤ T) (hp : ∀ s, p s ∈ Set.Icc 0 1)
    (hq : ∀ b : ℕ, t ≤ b → T ≤ b →
      ((Nat.pair b t:ℝ)+2) * p (Nat.pair b t) ≤ 6*T) :
    ∃ v : ℕ → ℝ, 2 + v 0 ≤ (raceScale A d : ℝ) * (L+(t:ℝ)+T+1)^(2*(d+1)) ∧
      ∀ s, 0 ≤ v s ∧ 2 * (stagePrice A d L s : ℝ) + p s * v (s+1) ≤ v s := by
  let m := raceStart d t T
  let v := fun s => racePotential A d L t (raceIndex t m s) s
  refine ⟨v,raceStart_price A d L t hT,fun s => ⟨racePotential_nonneg ..,?_⟩⟩
  obtain ⟨hb,hs⟩ := raceIndex_bound t m s
  obtain ⟨ht,hT',hu⟩ := raceStart_bound d t hT hb
  unfold v
  rw [raceIndex]
  split
  · rename_i he
    have hw := raceBoundary (A:=A) (L:=L) hu (hp _).1 (hq _ ht hT')
    conv_lhs at hw => lhs; rhs; rw [← he]
    conv_lhs at hw => rhs; lhs; rw [← he]
    conv_lhs at hw => rhs; rhs; arg 6; rw [← he]
    conv_rhs at hw => arg 6; rw [← he]
    exact hw
  · exact raceInterior (by omega) (hp _).2

theorem raceDeadline (A d L : ℕ) (hT : 0 ≤ T) :
    2 + (((⌈T⌉₊ + 2) * stagePrice A d L ⌈T⌉₊ : ℕ) : ℝ) ≤
      (((A * 3^(d+1) + 2) : ℕ) : ℝ) * (L + T + 1 : ℝ)^(d+1) := by
  let U := (L:ℝ)+T+1
  have hU : 1 ≤ U := by unfold U; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hN := Nat.ceil_lt_add_one hT
  have hu : (⌈T⌉₊:ℝ)+2 ≤ 3 * U := by unfold U; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hv : (L:ℝ)+⌈T⌉₊+2 ≤ 3 * U := by unfold U; linarith [Nat.cast_nonneg (α:=ℝ) L]
  unfold stagePrice
  push_cast
  calc
    _ ≤ 2*U^(d+1) + (3*U)*((A:ℝ)*(3*U)^d) := by
      refine add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hU)) ?_
      exact mul_le_mul hu (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _)
        (Nat.cast_nonneg _)) (by positivity) (by linarith)
    _ = _ := by unfold U; rw [mul_pow,pow_succ,pow_succ]; ring

end
end SantaClaus
