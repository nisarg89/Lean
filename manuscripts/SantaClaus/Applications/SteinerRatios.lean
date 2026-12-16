import SantaClaus.Gap.SteinerBudget

/-! The two grouped Steiner comparisons. Each leaves a factor of two of
slack, including for a guarantee in terms of the number of terminals. -/
noncomputable section
namespace SantaClaus

variable {x : GapSource} {g : DSTInput} {J r Λ : ℕ} {c C : ℝ}

/-- A polynomial in a size parameter fits in the bit budget when the
corresponding binary logarithm fits in the exponent. -/
theorem powerFits {z E : ℝ} (hz : 0 < z) (d : ℕ) (he : d * lg z ≤ E) :
    z^d ≤ (2 : ℝ)^E := by
  calc
    z^d = ((2:ℝ) ^ lg z)^d := by
      have h : (2:ℝ) ^ lg z = z :=
        Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hz
      rw [h]
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rwa [mul_comm])

-- uses:
theorem steinerSlack (gap : SteinerGapOutput x g J r Λ c C)
    (hc : 0 < c) (hK : 0 < x.K) (hH : 0 < x.H) {T : ℝ} (ht : x.K ≤ T)
    {β : ℝ} (h : 2*β*(J+2) ≤ (2 : ℝ)^(c*x.H/(4*T^2))) :
    2*β < rootFactor r / ((J:ℝ)+2) := by
  have hk : (0:ℝ) < x.K := by exact_mod_cast hK
  have hh : (0:ℝ) < x.H := by exact_mod_cast hH
  have ht' := hk.trans_le ht
  have hr := gap.2.2.2.1
  have h₁ : c*x.H/T^2 ≤ r := le_trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hk.le ht 2)) hr
  have h₂ : 0 < c*x.H/T^2 := by positivity
  rw [lt_div_iff₀ (by positivity)]
  apply h.trans_lt
  unfold rootFactor
  have e : (16384:ℝ) = (2:ℝ)^(14:ℝ) := by norm_num
  rw [e, ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  rw [show c*x.H/(4*T^2) = c*x.H/T^2/4 by field_simp]
  linarith

/-- The computable cutoff is evaluated at a fixed multiple of k^4.
The budget may increase arbitrarily once both lower bounds hold. -/
-- uses: steinerSizeRange steinerSlack powerFits
theorem effectiveSteinerMargin {α : ℕ → ℝ} (ha : Effective α)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ (B : ℕ) (τ : ℕ → ℕ), 0 < B ∧ Computable τ ∧
    ∀ (k : ℕ) (x : GapSource), 0 < k → 0 < x.K → x.K ≤ k^2 → 0 < x.H →
      (τ (B*k^4) : ℝ) ≤ c*x.H → (B:ℝ)*k^4*lg (2*k) ≤ x.H →
      ∀ g J r Λ, SteinerGapOutput x g J r Λ c C → ∀ u : DSTSize,
        2*α (dstSize u g) < rootFactor r / ((J:ℝ)+2) := by
  obtain ⟨_, τ, hτ, ht⟩ := ha
  obtain ⟨b, hb⟩ := exists_nat_ge (2 * (C+2))
  obtain ⟨B, hB⟩ := exists_nat_ge (max (8*C/c) (8*((b:ℝ)+2)/c))
  obtain ⟨hB₁, hB₂⟩ := max_le_iff.mp hB
  have hBpos : (0:ℝ) < B := lt_of_lt_of_le (by positivity) hB₁
  have hBnat : 0 < B := by exact_mod_cast hBpos
  refine ⟨B, τ, hBnat, hτ, ?_⟩
  intro k x hk hK hKk hH hτk hsize g J r Λ gap u
  let b' := B*k^4
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hkpos := lt_of_lt_of_le zero_lt_one hk'
  have hK' : (x.K:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hKk
  have hM := steinerSizeRange gap u
  have hcut : τ b' ≤ dstSize u g := by
    have hτ' : (τ b' : ℝ) ≤ (2:ℝ) ^ (τ b') := by
      exact_mod_cast (show τ b' < 2 ^ τ b' from Nat.lt_two_pow_self).le
    have hτ'' : (τ b' : ℝ) ≤ dstSize u g := by
      rw [← Real.rpow_natCast] at hτ'
      exact hτ'.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hτk).trans hM.1)
    exact_mod_cast hτ''
  let E := c*x.H/(8*(k:ℝ)^4)
  have hb' : 0 < b' := by unfold b'; positivity
  have hfactor : α (dstSize u g) ≤ (2:ℝ) ^ E := by
    calc
      _ ≤ (dstSize u g : ℝ) ^ (1 / (b':ℝ)) := (ht _ hb').2 _ hcut
      _ ≤ ((2:ℝ) ^ (C*x.H)) ^ (1 / (b':ℝ)) :=
        Real.rpow_le_rpow (by positivity) hM.2 (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold E b'
        push_cast
        have hbc := (div_le_iff₀ hc).mp hB₁
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg (α:=ℝ) x.H), hbc]
  have hj : (J:ℝ) ≤ C*(k:ℝ)^2 :=
    gap.2.2.1.trans (mul_le_mul_of_nonneg_left hK' hC.le)
  have hpow : 2*((J:ℝ)+2) ≤ (2*(k:ℝ))^(b+2) := by
    have hb₂ : (b:ℝ) ≤ (2:ℝ)^b :=
      by exact_mod_cast (show b < 2^b from Nat.lt_two_pow_self).le
    have h₂ := hb₂.trans (pow_le_pow_left₀ (by norm_num)
      (by linarith : (2:ℝ) ≤ 2*k) b)
    have h₃ := mul_le_mul_of_nonneg_right (hb.trans h₂) (sq_nonneg (k:ℝ))
    rw [pow_add]
    nlinarith only [hj, h₃, one_le_pow₀ hk' (n:=2), Nat.cast_nonneg (α:=ℝ) J]
  have hlog : 0 ≤ lg (2*k) := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith)
  have he : ((b+2 : ℕ):ℝ) * lg (2*k) ≤ E := by
    unfold E
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have hbc := (div_le_iff₀ hc).mp hB₂
    have hbc' := mul_le_mul_of_nonneg_right hbc
      (show 0 ≤ (k:ℝ)^4 * lg (2*k) by positivity)
    linarith only [hbc', mul_le_mul_of_nonneg_left hsize hc.le]
  have hcost := hpow.trans (powerFits (by positivity) (b+2) he)
  apply steinerSlack gap hc hK hH hK'
  calc
    _ = α (dstSize u g) * (2*((J:ℝ)+2)) := by ring
    _ ≤ (2:ℝ)^E * (2:ℝ)^E := mul_le_mul hfactor hcost (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      unfold E
      field_simp
      ring

/-- For H between N/t and WN it suffices to keep B t^3 log₂ N ≤ N. -/
-- uses: steinerSizeRange steinerSlack powerFits
theorem polylogSteinerMargin {α : ℕ → ℝ} (ha : Polylog α)
    (hc : 0 < c) (hC : 0 < C) {W : ℝ} (hw : 0 < W) :
    ∃ B : ℕ, 0 < B ∧ ∀ (N t : ℕ) (x : GapSource), 2 ≤ N → 0 < x.K →
      x.K ≤ t → t ≤ N → N ≤ x.H*t → (x.H:ℝ) ≤ W*N →
      (B:ℝ)*t^3*lg N ≤ N →
      ∀ g J r Λ, SteinerGapOutput x g J r Λ c C → ∀ u : DSTSize,
        2*α (dstSize u g) < rootFactor r / ((J:ℝ)+2) := by
  obtain ⟨_, P, d, hp, bound⟩ := ha
  obtain ⟨b, hb⟩ := exists_nat_ge (2*P*(C*W)^d*(C+2))
  let a := b+d+1
  obtain ⟨B, hB⟩ := exists_nat_ge (4*(a:ℝ)/c)
  have ha₀ : 0 < a := by unfold a; omega
  have hb₀ : (0:ℝ) < B := lt_of_lt_of_le (by positivity) hB
  refine ⟨B, by exact_mod_cast hb₀, ?_⟩
  intro N t x hN hK hKt htN hNh hhN hsize g J r Λ gap u
  have ht : 0 < t := by omega
  have hh : 0 < x.H := Nat.pos_of_ne_zero fun he => by rw [he, zero_mul] at hNh; omega
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := by linarith
  have hM := steinerSizeRange gap u
  have hM₂ : 2 ≤ dstSize u g := by
    have h1 : (1:ℝ) < dstSize u g :=
      (Real.one_lt_rpow (by norm_num) (by positivity)).trans_le hM.1
    exact_mod_cast (show 1 < dstSize u g by exact_mod_cast h1)
  have hM' : (2:ℝ) ≤ dstSize u g := by exact_mod_cast hM₂
  have hp' : 0 < (dstSize u g:ℝ) := by linarith
  have hl : lg (dstSize u g) ≤ C*x.H :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp').mpr hM.2
  have hlg : 0 ≤ lg (dstSize u g) :=
    Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith)
  have hpow : α (dstSize u g) ≤ P * (C*W*N)^d := by
    apply (bound _ hM₂).trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply pow_le_pow_left₀ hlg
    rw [mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left hhN hC.le)
  have hKN : (x.K:ℝ) ≤ N := by exact_mod_cast hKt.trans htN
  have hj : (J:ℝ) + 2 ≤ (C+2)*N := by
    have := gap.2.2.1.trans (mul_le_mul_of_nonneg_left hKN hC.le)
    linarith
  have hb' : 2*P*(C*W)^d*(C+2) ≤ (N:ℝ)^b := by
    have hb₂ : (b:ℝ) ≤ (2:ℝ)^b :=
      by exact_mod_cast (show b < 2^b from Nat.lt_two_pow_self).le
    exact hb.trans (hb₂.trans (pow_le_pow_left₀ (by norm_num) hN' b))
  have hz : 2 * α (dstSize u g) * (J+2) ≤ (N:ℝ)^a := by
    calc
      _ ≤ 2 * (P*(C*W*N)^d) * ((C+2)*N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hj
          (by positivity) (by positivity)
      _ = (2*P*(C*W)^d*(C+2)) * ((N:ℝ)^d*N) := by rw [mul_pow]; ring
      _ ≤ (N:ℝ)^b * ((N:ℝ)^d*N) := mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = (N:ℝ)^a := by unfold a; rw [pow_succ, pow_add]; ring
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hh' : (N:ℝ) ≤ x.H * (t:ℝ) := by exact_mod_cast hNh
  have he : (a:ℝ) * lg N ≤ c*x.H/(4*(t:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ ht'
    have hL : 0 ≤ lg N := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith)
    have hbc := (div_le_iff₀ hc).mp hB
    have hbc' := mul_le_mul_of_nonneg_right hbc
      (show 0 ≤ (t:ℝ)^3 * lg N by positivity)
    linarith only [hbc', mul_le_mul_of_nonneg_left (hsize.trans hh') hc.le]
  apply steinerSlack gap hc hK hh (by exact_mod_cast hKt : (x.K:ℝ) ≤ t)
  exact hz.trans (powerFits hN₀ a he)

-- uses: steinerIntegerTest
theorem steinerApproxOutput {α : ℕ → ℝ} {u : DSTSize}
    (hα : Factor α) (alg : DSTApprox u α) :
    ∃ (M : Machine) (Q d : ℕ), ∀ x g J r Λ c C,
      SteinerGapOutput x g J r Λ c C →
      2*α (dstSize u g) < rootFactor r / ((J:ℝ)+2) →
      ∃ a, spans g a ∧
        Runs M (dstBits g) (arcBits g a) ((Q : ℝ)*((dstBits g).length + 1 : ℝ)^d) ∧
        (dstTest a.card Λ r = true ↔ gapYes x) := by
  obtain ⟨M, Q, d, hM⟩ := alg
  refine ⟨M, Q, d, ?_⟩
  intro x g J r Λ c C gap small
  have hpos : 0 < dstSize u g := by
    cases u with
    | terminals => exact Finset.card_pos.mpr g.positive
    | vertices => exact Nat.zero_lt_of_lt g.root.isLt
  have hf : 0 ≤ α (dstSize u g) := le_trans zero_le_one (hα _ hpos)
  obtain ⟨_, hr, a, rfl, ha, hb⟩ := hM g
  exact ⟨a, ha, hr, steinerIntegerTest gap a ha _ hf (by linarith) hb⟩

end SantaClaus
