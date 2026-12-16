import SantaClaus.Algorithm.TerminalProducts
import SantaClaus.Algorithm.Estimator

/-! The full estimator is concave in the allowed two-terminal direction. -/
noncomputable section
namespace SantaClaus
variable {E B G : Type*}

def initialMark (n h : ℕ) (s : Finset E) (b : Finset B) (g : Finset G) (c : E → ℝ)
    (a : B → E → DualNumber ℝ) (z : G → E → DualNumber ℝ) (p : E → ℝ) : ℝ :=
  treeMark n h (∑ i ∈ s, c i * p i)
    (∑ k ∈ b, (∏ i ∈ s, keepMoment (p i) (a k i)).fst)
    (∑ k ∈ g, (∏ i ∈ s, keepMoment (p i) (z k i)).snd)

def pairDirection (s : Finset E) (δ : E → ℝ) : Prop :=
  (∀ i ∈ s, δ i = 0) ∨
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ δ i = 1 ∧ δ j = -1 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → δ k = 0

theorem terminal_interpolation (n h : ℕ) (s : Finset E) (b : Finset B) (g : Finset G)
    (c : E → ℝ) (a : B → E → DualNumber ℝ) (z : G → E → DualNumber ℝ)
    (ha : ∀ k ∈ b, ∀ i ∈ s, 1 ≤ (a k i).fst ∧ 0 ≤ (a k i).snd)
    (hz : ∀ k ∈ g, ∀ i ∈ s, 1 ≤ (z k i).fst ∧ 0 ≤ (z k i).snd)
    (p δ : E → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hd : pairDirection s δ)
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    SwapBound l r (fun t => initialMark n h s b g c a z (fun i => p i + t * δ i)) := by
  classical
  have hv : SwapBound l r (fun t => ∑ i ∈ s, c i * (p i + t * δ i)) := by
    refine SwapBound.sum s (f := fun i t => c i * (p i + t * δ i)) fun i _ => ?_
    unfold SwapBound
    exact le_of_eq (by ring)
  let P (u : E → DualNumber ℝ) (t : ℝ) :=
    ∏ i ∈ s, keepMoment (p i + t * δ i) (u i)
  have hprod (u : E → DualNumber ℝ) (hu : ∀ i ∈ s, 1 ≤ (u i).fst ∧ 0 ≤ (u i).snd) :
      SwapBound l r (fun t => (P u t).fst) ∧ SwapBound l r (fun t => (P u t).snd) := by
    rcases hd with h₀|⟨i,hi,j,hj,hne,h₁,h₂,h₀⟩
    · have he (t : ℝ) : P u t = ∏ i ∈ s, keepMoment (p i) (u i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [h₀ i hi, mul_zero, add_zero]
      simp only [SwapBound, he]
      constructor <;> exact le_of_eq (by ring)
    · let s' := (s.erase i).erase j
      have hsub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨h₃,h₄⟩ := keep_prod_nonneg s' p u (fun i hi => hp i (hsub hi))
        (fun i hi => hu i (hsub hi))
      have hh := swap_moment _ _ _ (p i) (p j) (hu i hi) (hu j hj)
        ⟨zero_le_one.trans h₃, h₄⟩ hl hr
      simp only [P, swap_prod_split s p δ u hne hi hj h₁ h₂ h₀]
      exact hh
  have hb := SwapBound.sum b (f := fun k t => (P (a k) t).fst)
    (fun k hk => (hprod (a k) (ha k hk)).1)
  have hg := SwapBound.sum g (f := fun k t => (P (z k) t).snd)
    (fun k hk => (hprod (z k) (hz k hk)).2)
  have hsum := hb.add (hg.scale (by norm_num : (0 : ℝ) ≤ 32))
  have hfinal := hv.add (hsum.scale
    (by positivity : (0 : ℝ) ≤ ((2 : ℝ)^(congestionSC n h / 16))⁻¹))
  convert hfinal using 1
  funext t
  unfold initialMark treeMark P
  rw [div_eq_mul_inv, mul_comm _ ((2 : ℝ) ^ (congestionSC n h / 16))⁻¹]

end SantaClaus
