import SantaClaus.Applications.MinSelect

/-! Quantitative guarantees of the SAT grouping choice, uniformly down to
a normalized one-variable source. -/
noncomputable section
namespace SantaClaus.MinGroup

def Fits (d B : ℕ) (good : Source → ℕ → ℕ → Prop) := ∀ s : Source,
  1 ≤ s.k → s.a = 3 → good s (count d B s.k) (height d B s.k)

def satLog (B : ℕ) (s : Source) (t H : ℕ) :=
  let k := stretch B*s.k
  s.a = 3 ∧ 2 ≤ k ∧ t ≤ k ∧ k ≤ H*t ∧ H ≤ 48*k ∧ (B:ℝ)*t^3*lg k ≤ k

variable {d B n : ℕ}

-- uses: crossing stretching
theorem charged (d B : ℕ) (hn : 1 ≤ n) :
    B * count d B n ^ (d+1) ≤ stretch B*n := by
  obtain ⟨_,_,h,_⟩ := crossing d B hn
  rcases h with ht | ht
  · rw [ht,one_pow,mul_one]
    exact (Nat.le_mul_of_pos_right B (by omega : 0 < 2*B+3)).trans
      ((stretching B).2.trans (Nat.le_mul_of_pos_right _ hn))
  · have hw : 1 ≤ weight d n := by unfold weight; split <;> omega
    have hd : B ≤ cost B :=
      (Nat.le_mul_of_pos_right B (by omega : 0 < 2*B+3)).trans (Nat.le_succ _)
    exact (Nat.mul_le_mul_right _ hd).trans
      ((Nat.le_mul_of_pos_right _ hw).trans
        (ht.trans (Nat.le_mul_of_pos_left _ (by have := (stretching B).1; omega))))

-- uses: crossing stretching height_interval charged
theorem allowed (hd : 1 ≤ d) (hb : 1 ≤ B) (s : Source)
    (hs : EqualityMachine.Admissible s) (hk : 1 ≤ s.k) (hv : s.V = 1) (ha : s.a = 3) :
    Allowed s d (count d B s.k) (height d B s.k) := by
  let t := count d B s.k
  let H := height d B s.k
  obtain ⟨ht,htk,_,_⟩ := crossing d B hk
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have lo : 24 * (stretch B*s.k) ≤ H*t := (height_interval d B ht htk rfl).1
  have hst : 0 < stretch B := by have := (stretching B).1; omega
  have base : 24 * s.k ≤ H*t := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hst)).trans lo
  have cap : t^d ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [← pow_succ]
    exact (Nat.le_mul_of_pos_left _ hb).trans ((charged d B hk).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 24)).trans lo))
  refine ⟨hs,ht,htk,(Nat.le_self_pow (by omega : d ≠ 0) _).trans cap,?_,?_⟩
  · have hx : s.x = (s.k:ℝ) := by
      have hlog : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
      simp [Source.x,hv,hlog]
    rw [hx,← mul_div_assoc]
    apply (div_le_iff₀ ht').mpr
    exact_mod_cast base
  · simpa [width,ha] using cap

-- uses: crossing height_interval charged
theorem scheduleFits (B : ℕ) : Fits 3 B (scheduleBudget B) := by
  intro s hk ha
  obtain ⟨ht,htk,_,_⟩ := crossing 3 B hk
  have lo := (height_interval 3 B ht htk rfl).1
  simp only [scheduleBudget,width,ha,↓reduceIte,pow_one]
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [mul_assoc,← pow_succ]
  exact (charged 3 B hk).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 24)).trans lo)

-- uses: crossing stretching height_interval roundsLog_bounds
theorem logFits (B : ℕ) : Fits 2 B (satLog B) := by
  intro s hk ha
  let n := s.k
  let t := count 2 B n
  have hn : 1 ≤ n := hk
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  obtain ⟨ht,htn,choice,_⟩ := crossing 2 B hn
  obtain ⟨lo,hi⟩ := height_interval 2 B ht htn rfl
  obtain ⟨hs,hB⟩ := stretching B
  have hsn : n ≤ stretch B * n := Nat.le_mul_of_pos_left _ (by omega)
  have h2 := hs.trans (Nat.le_mul_of_pos_right (stretch B) hn)
  have hh := (Nat.le_mul_of_pos_right _ ht).trans hi
  refine ⟨ha,h2,htn.trans hsn,by exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 24)) lo,hh,?_⟩
  have expand : lg (↑(stretch B * n) : ℝ) = (2*(B:ℝ)+2)+lg n := by
    change Real.logb 2 ((↑(stretch B * n)) : ℝ) = _ + Real.logb 2 n
    unfold stretch
    rw [Nat.cast_mul,Real.logb_mul (by positivity) hpos.ne',Nat.cast_pow,
      Real.logb_pow,Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  change (B:ℝ)*t^3*lg (↑(stretch B * n) : ℝ) ≤ ↑(stretch B * n)
  rw [expand]
  rcases choice with he | he
  · have lt : lg n ≤ n := by
      apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hpos).mpr
      rw [Real.rpow_natCast]
      exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
    have bound : (2*(B:ℝ)+2)+lg n ≤ (2*(B:ℝ)+3)*n := by
      nlinarith [mul_le_mul_of_nonneg_left hn' (show (0:ℝ) ≤ B by positivity)]
    rw [show t = 1 from he,Nat.cast_one,one_pow,mul_one]
    apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg B)).trans
    rw [← mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right n hB
  · have hw : (1:ℝ) ≤ weight 2 n := by
      exact_mod_cast (show 1 ≤ weight 2 n by simp [weight])
    have lt : lg n ≤ (weight 2 n:ℝ) := by
      apply (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hpos
        (show (n:ℝ) ≤ 2*n by linarith)).trans
      exact (roundsLog_bounds hn).2.1.trans (by simp [weight])
    have bound : (2*(B:ℝ)+2)+lg n ≤ (2*(B:ℝ)+3)*weight 2 n := by
      nlinarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ B by positivity)]
    apply (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ B*t^3)).trans
    rw [mul_mul_mul_comm,← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_succ (B*(2*B+3))))).trans (he.trans hsn)

-- uses: polylogSteinerMargin
theorem satLog_ready {c C : ℝ} {α : ℕ → ℝ}
    (hc : 0 < c) (hC : 0 < C) (h : Polylog α) :
    ∃ B : ℕ, 0 < B ∧ NetworkSlack c C α (satLog B) := by
  obtain ⟨B,hB,ready⟩ := polylogSteinerMargin h hc hC (by norm_num : (0:ℝ)<48)
  refine ⟨B,hB,?_⟩
  rintro s t H _ ⟨ha,hk,htk,lo,hi,cap⟩ x hv hx ht
  apply ready (stretch B*s.k) t x hk hv.1 (by simpa [width,ha] using ht) htk
  · rw [hx]
    exact lo
  · rw [hx]
    exact_mod_cast hi
  · exact cap

end SantaClaus.MinGroup
