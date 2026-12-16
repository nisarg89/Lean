import SantaClaus.Appendix.QueueLaw

/-! Polynomial charges for unboundedly many adaptive edge queries. -/
namespace SantaClaus
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {I : Inst}

def callPrice (C k L : ℕ) (t : ℝ≥0∞) : ℝ≥0∞ := C * (L+t)^k

def remainingPrice (C k L t : ℕ) (ω : Labeling I) : ℝ≥0∞ :=
  callPrice C k L (queryLimit ω) * (queryLimit ω - t + I.m + 1)

def samplerDegree (k : ℕ) := (k+2)+(momentDegree k + k + 1)

def samplerFactor (C k : ℕ) := C * 2^(k+1) * (2^(k+1) + 1)

variable (C k L : ℕ)

theorem callPrice_mono : Monotone (callPrice C k L) := by
  intro a b h
  exact mul_le_mul_right (pow_le_pow_left₀ zero_le (add_le_add_right h _) _) _

-- uses: callPrice_mono
theorem remainingPrice_ticket {ω : Labeling I} {t : ℕ} (ht : t ≤ queryLimit ω) :
    callPrice C k L t * (I.m + 1 : ℝ≥0∞) ≤ remainingPrice C k L t ω := by
  refine mul_le_mul (callPrice_mono C k L ht) ?_ zero_le zero_le
  exact add_le_add_left (le_add_of_nonneg_left zero_le) _

-- uses: callPrice_mono
theorem remainingPrice_query {ω : Labeling I} {t : ℕ} (ht : (t : ℝ≥0∞) + 1 ≤ queryLimit ω) :
    callPrice C k L t + remainingPrice C k L (t+1) ω ≤ remainingPrice C k L t ω := by
  have h₀ : (t : ℝ≥0∞) ≤ queryLimit ω := (le_add_of_nonneg_right zero_le).trans ht
  have he : queryLimit ω - (t + 1 : ℕ) + 1 = queryLimit ω - t := by
    have h := congrArg (fun z : ℝ≥0∞ => z - t) (tsub_add_cancel_of_le ht)
    rw [add_comm (t:ℝ≥0∞),← add_assoc,ENNReal.add_sub_cancel_right (ENNReal.natCast_ne_top _)] at h
    simpa [add_comm] using h
  refine (add_le_add_left (callPrice_mono C k L h₀) _).trans ?_
  unfold remainingPrice
  rw [← he]
  exact le_of_eq (by ring)

theorem pairPower (x y : ℝ≥0∞) (r : ℕ) :
    (x+y)^r ≤ 2^r * (x^r+y^r) := by
  rcases le_total x y with h | h
  · calc
      _ ≤ (2*y)^r := pow_le_pow_left₀ zero_le (by rw [two_mul]; exact add_le_add_left h _) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_right (le_add_of_nonneg_left zero_le) _
  · calc
      _ ≤ (2*x)^r := pow_le_pow_left₀ zero_le (by rw [two_mul]; exact add_le_add_right h _) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_right (le_add_of_nonneg_right zero_le) _

-- uses: pairPower
theorem remainingPrice_zero (hm : I.m+1 ≤ L) (hn : I.n+1 ≤ L) (ω : Labeling I) :
    remainingPrice C k L 0 ω ≤ (C : ℝ≥0∞) * 2^(k+1) *
      ((2*L : ℝ≥0∞)^(k+1) + (∑ g : Fin I.m, (I.n : ℝ≥0∞) * totalVisits g ω)^(k+1)) := by
  let Q := ∑ g : Fin I.m, (I.n : ℝ≥0∞) * totalVisits g ω
  have hn' : (I.n : ℝ≥0∞) ≤ L := Nat.cast_le.mpr (by omega)
  have hm' : (I.m:ℝ≥0∞) + 1 ≤ L := by exact_mod_cast hm
  have hx : (L:ℝ≥0∞) + queryLimit ω ≤ 2*L+Q := by
    rw [queryLimit,two_mul,← add_assoc]
    exact add_le_add_left (add_le_add_right hn' _) _
  have hy : queryLimit ω + I.m + 1 ≤ 2*L+Q := by
    rw [add_assoc,add_comm (queryLimit ω)]
    exact (add_le_add_left hm' _).trans hx
  rw [remainingPrice,callPrice,Nat.cast_zero,tsub_zero,mul_assoc,mul_assoc]
  apply mul_le_mul_right
  refine le_trans ?_ (pairPower _ _ _)
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ zero_le hx _) hy zero_le zero_le

-- uses: remainingPrice_zero explorationQueries_moment
theorem remainingPrice_bound (D : RequestLaw I) (hD : D.fits) (hm : I.m+1 ≤ L) (hn : I.n+1 ≤ L) :
    (∫⁻ ω, remainingPrice C k L 0 ω ∂edgeMeasure D) ≤
      (samplerFactor C k : ℝ≥0∞) * (L : ℝ≥0∞)^(samplerDegree k) := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  have hm' : (I.m : ℝ≥0∞) + 1 ≤ L := by exact_mod_cast hm
  have hn' : (I.n : ℝ≥0∞) + 1 ≤ L := by exact_mod_cast hn
  have hL : (1 : ℝ≥0∞) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hp : (L : ℝ≥0∞)^(k+1) ≤ (L : ℝ≥0∞)^(samplerDegree k) :=
    pow_le_pow_right₀ hL (by unfold samplerDegree; omega)
  have hx : (I.m + 1 : ℝ≥0∞)^(k+2) * (I.n + 1 : ℝ≥0∞)^(momentDegree k + k + 1) ≤
      (L : ℝ≥0∞)^(samplerDegree k) := by
    rw [samplerDegree,pow_add (L : ℝ≥0∞)]
    exact mul_le_mul (pow_le_pow_left₀ zero_le hm' _) (pow_le_pow_left₀ zero_le hn' _)
      zero_le zero_le
  refine (lintegral_mono (remainingPrice_zero C k L hm hn)).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one,mul_pow,samplerFactor]
  push_cast
  rw [mul_assoc ((C : ℝ≥0∞) * 2^(k+1)),add_mul,one_mul]
  exact mul_le_mul_right (add_le_add (mul_le_mul_right hp _)
    ((explorationQueries_moment D hD k).trans hx)) _

end
end SantaClaus
