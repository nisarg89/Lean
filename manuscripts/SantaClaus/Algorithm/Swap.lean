import SantaClaus.Algorithm.Moments

/-! Opposite changes to two terminal flows do not increase the
conditional pessimistic estimator at both ends of an interval. -/
noncomputable section
namespace SantaClaus

def swapMark (a b z : DualNumber ℝ) (x y t : ℝ) : DualNumber ℝ :=
  keepMoment (x+t) a * keepMoment (y-t) b * z

def SwapBound (l r : ℝ) (f : ℝ → ℝ) : Prop :=
  r * f (-l) + l * f r ≤ (l+r) * f 0

theorem swap_moment (a b z : DualNumber ℝ) (x y : ℝ)
    (ha : 1 ≤ a.fst ∧ 0 ≤ a.snd) (hb : 1 ≤ b.fst ∧ 0 ≤ b.snd)
    (hz : 0 ≤ z.fst ∧ 0 ≤ z.snd) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    SwapBound l r (fun t => (swapMark a b z x y t).fst) ∧
    SwapBound l r (fun t => (swapMark a b z x y t).snd) := by
  have a₀ := sub_nonneg.mpr ha.1
  have b₀ := sub_nonneg.mpr hb.1
  obtain ⟨_, a₁⟩ := ha
  obtain ⟨_, b₁⟩ := hb
  obtain ⟨z₀, z₁⟩ := hz
  have h₁ : 0 ≤ l*r*(l+r)*((a.fst-1)*(b.fst-1)*z.fst) := by positivity
  have h₂ : 0 ≤ l*r*(l+r)*((a.fst-1)*(b.fst-1)*z.snd +
      ((a.fst-1)*b.snd + a.snd*(b.fst-1))*z.fst) := by positivity
  have hf (p : ℝ) (u : DualNumber ℝ) : (keepMoment p u).fst = 1 + p*(u.fst-1) := rfl
  have hs (p : ℝ) (u : DualNumber ℝ) : (keepMoment p u).snd = p*u.snd := rfl
  simp only [SwapBound, swapMark, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, hf, hs]
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

theorem SwapBound.affine (a b l r : ℝ) :
    SwapBound l r (fun t => a + b*t) := by
  unfold SwapBound
  exact le_of_eq (by ring)

theorem SwapBound.add {l r : ℝ} {f g : ℝ → ℝ} (hf : SwapBound l r f) (hg : SwapBound l r g) :
    SwapBound l r (fun t => f t + g t) := by
  unfold SwapBound at *
  linarith

theorem SwapBound.scale {l r c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hf : SwapBound l r f) :
    SwapBound l r (fun t => c * f t) := by
  unfold SwapBound at *
  linarith [mul_le_mul_of_nonneg_left hf hc]

theorem SwapBound.sum {ι : Type*} (s : Finset ι) {l r : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, SwapBound l r (f i)) :
    SwapBound l r (fun t => ∑ i ∈ s, f i t) := by
  unfold SwapBound
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hf

theorem SwapBound.choose {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : SwapBound l r f) : min (f (-l)) (f r) ≤ f 0 := by
  unfold SwapBound at hf
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  linarith [mul_lt_mul_of_pos_left h₁ hr, mul_lt_mul_of_pos_left h₂ hl]

end SantaClaus
