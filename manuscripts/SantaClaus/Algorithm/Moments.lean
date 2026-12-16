import SantaClaus.Algorithm.EstimatorBounds

/-! The expectations E[Φ] and E[WΦ] are a dual number. Multiplication
combines independent collections by adding their charges. -/
noncomputable section
namespace SantaClaus
variable {ι R : Type*}

/-- The inactive outcome contributes the pair (1,0). -/
def keepMoment [CommRing R] (p : R) (a : DualNumber R) : DualNumber R :=
  (1 + p * (a.fst - 1), p * a.snd)

def nodeMoment [Field R] (d w : R) : DualNumber R :=
  (1 + d/16, w * (1 + d/16))

def MomentBound (h : ℕ) (w : ℝ) (a : DualNumber ℝ) : Prop :=
  1 ≤ a.fst ∧ 0 ≤ a.snd ∧ 0 ≤ w ∧ a.snd ≤ 2^h * w

def ProductBound (h : ℕ) (w : ℝ) (a : DualNumber ℝ) : Prop :=
  1 ≤ a.fst ∧ 0 ≤ a.snd ∧ 0 ≤ w ∧ a.snd ≤ 2^h * w * a.fst

theorem keepMoment_bound {h : ℕ} {w p : ℝ} {a : DualNumber ℝ}
    (ha : MomentBound h w a) (hp : 0 ≤ p) :
    ProductBound h (p*w) (keepMoment p a) := by
  obtain ⟨hf, hz, hw, h⟩ := ha
  have h₁ : 1 ≤ (keepMoment p a).fst :=
    le_add_of_nonneg_right (mul_nonneg hp (sub_nonneg.mpr hf))
  refine ⟨h₁, mul_nonneg hp hz, mul_nonneg hp hw, ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h₁)
  change p * a.snd ≤ _
  linarith [mul_le_mul_of_nonneg_left h hp]

theorem nodeMoment_bound (h : ℕ) {d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) :
    ProductBound h w (nodeMoment d w) := by
  have h₁ : 1 ≤ (nodeMoment d w).fst := le_add_of_nonneg_right (by positivity)
  refine ⟨h₁, mul_nonneg hw (zero_le_one.trans h₁), hw, ?_⟩
  change w * (nodeMoment d w).fst ≤ _
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hw (one_le_pow₀ (by norm_num))) (zero_le_one.trans h₁)

theorem productBound_mul {h : ℕ} {v w : ℝ} {a b : DualNumber ℝ}
    (ha : ProductBound h v a) (hb : ProductBound h w b) :
    ProductBound h (v+w) (a*b) := by
  obtain ⟨ha₁, ha₂, hv, ha₃⟩ := ha
  obtain ⟨hb₁, hb₂, hw, hb₃⟩ := hb
  have ha₀ := zero_le_one.trans ha₁
  have hb₀ := zero_le_one.trans hb₁
  unfold ProductBound
  rw [TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
  refine ⟨one_le_mul_of_one_le_of_one_le ha₁ hb₁, by positivity, by positivity, ?_⟩
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hb₃ ha₀)
    (mul_le_mul_of_nonneg_right ha₃ hb₀)) ?_
  exact le_of_eq (by ring)

theorem moment_fst_prod (s : Finset ι) (a : ι → DualNumber ℝ) :
    (∏ i ∈ s, a i).fst = ∏ i ∈ s, (a i).fst := by
  exact map_prod (TrivSqZeroExt.fstHom ℝ ℝ ℝ) a s

theorem productBound_finish {h : ℕ} {w : ℝ} {a : DualNumber ℝ}
    (ha : ProductBound h w a) (hf : a.fst ≤ 2) :
    MomentBound (h+1) w a := by
  obtain ⟨ha₁, ha₂, hw, ha₃⟩ := ha
  refine ⟨ha₁, ha₂, hw, ha₃.trans ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ 2^h * w by positivity)]

end SantaClaus
