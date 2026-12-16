import SantaClaus.Algorithm.TreeMoments
import SantaClaus.Algorithm.EstimatorBudget

/-! Summing the conditional bounds and recovering the selected-node guarantees. -/
noncomputable section
namespace SantaClaus
variable {α β γ ι : Type*}

def treeMark (n h : ℕ) (value load charge : ℝ) : ℝ :=
  value + (load + 32*charge) / 2^(congestionSC n h / 16)

theorem treeMark_small {n h : ℕ} (hn : 0 < n)
    (s : Finset α) (b : Finset β) (f : Finset γ)
    (p : α → ℝ) (z : α → ι → ℝ) (edges : α → Finset ι)
    (F : β → DualNumber ℝ) (W : γ → DualNumber ℝ) (q : γ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpsum : ∑ i ∈ s, p i ≤ 2*n)
    (hz : ∀ i ∈ s, ∀ j ∈ edges i, lossSC n h * z i j ≤ 1)
    (hmean : ∀ i ∈ s, 3/32 ≤ ∑ j ∈ edges i, z i j)
    (hb : b.card ≤ 2*n) (hF : ∀ i ∈ b, (F i).fst ≤ 2)
    (hW : ∀ i ∈ f, MomentBound (h+1) (q i) (W i)) (hq : ∑ i ∈ f, q i ≤ 4*n) :
    treeMark n h (∑ i ∈ s, p i * valueMark (lossSC n h) (edges i) (z i))
      (∑ i ∈ b, (F i).fst) (∑ i ∈ f, (W i).snd) < 1 := by
  let E := Real.exp (-(lossSC n h : ℝ) / 320)
  have hval : (∑ i ∈ s, p i * valueMark (lossSC n h) (edges i) (z i)) < 1/8 := by
    calc
      _ ≤ ∑ i ∈ s, p i * (2*E) := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left
          (valueMark_bound _ _ _ (hz i hi) (hmean i hi)) (hp i hi)
      _ = (∑ i ∈ s, p i) * (2*E) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (n : ℝ) * (2*E) := mul_le_mul_of_nonneg_right hpsum (by unfold E; positivity)
      _ = 4 * (n : ℝ) * E := by ring
      _ < _ := estimator_value_budget hn h
  have hb' := hb.trans (roundsLog_bounds hn).2.2.2.2
  have hload : (∑ i ∈ b, (F i).fst) ≤ (2 : ℝ)^(roundsLog n + 1) := by
    refine (Finset.sum_le_sum hF).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb') (by norm_num)
  have hcharge : (∑ i ∈ f, (W i).snd) ≤ 2^(h+1) * (4 * (n : ℝ)) := by
    refine (Finset.sum_le_sum (fun i hi => (hW i hi).2.2.2)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  refine lt_of_le_of_lt ?_ (estimator_load_budget hn h)
  exact add_le_add hval.le (div_le_div_of_nonneg_right
    (add_le_add hload (by linarith only [hcharge])) (by positivity))

theorem treeMark_recover {n h : ℕ}
    (s : Finset α) (b : Finset β) (f : Finset γ)
    (z : α → ι → ℝ) (edges : α → Finset ι)
    (d : β → α → ℝ) (e : γ → α → ℝ) (w : γ → ℝ)
    (hz : ∀ i ∈ s, ∀ j ∈ edges i, 0 ≤ z i j ∧ lossSC n h * z i j ≤ 1)
    (hd : ∀ g ∈ b, ∀ i ∈ s, 0 ≤ d g i ∧ d g i ≤ 2)
    (he : ∀ g ∈ f, ∀ i ∈ s, 0 ≤ e g i ∧ e g i ≤ 2)
    (hw : ∀ g ∈ f, 0 ≤ w g)
    (hsmall : treeMark n h (∑ i ∈ s, valueMark (lossSC n h) (edges i) (z i))
      (∑ g ∈ b, loadMark s (d g)) (∑ g ∈ f, w g * loadMark s (e g)) < 1) :
    (∀ i ∈ s, 1/16 < ∑ j ∈ edges i, z i j) ∧
    (∀ g ∈ b, ∑ i ∈ s, d g i ≤ congestionSC n h) ∧
    (∑ g ∈ f with (congestionSC n h : ℝ) < ∑ i ∈ s, e g i, w g) < 1/32 := by
  let A i := valueMark (lossSC n h) (edges i) (z i)
  let B g := loadMark s (d g)
  let C g := w g * loadMark s (e g)
  let D := (2 : ℝ)^(congestionSC n h / 16)
  have hD : 0 < D := by unfold D; positivity
  have hA (i : α) (hi : i ∈ s) : 0 ≤ A i := by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j hj => ?_)
    linarith [(hz i hi j hj).2]
  have hB (g : β) (hg : g ∈ b) : 0 ≤ B g :=
    le_trans (by positivity) (loadMark_lower s (d g) (hd g hg))
  have hC (g : γ) (hg : g ∈ f) : 0 ≤ C g :=
    mul_nonneg (hw g hg) (le_trans (by positivity) (loadMark_lower s (e g) (he g hg)))
  have hA' := Finset.sum_nonneg hA
  have hB' := Finset.sum_nonneg hB
  have hC' := Finset.sum_nonneg hC
  change (∑ i ∈ s, A i) + ((∑ g ∈ b, B g) + 32 * ∑ g ∈ f, C g) / D < 1 at hsmall
  have hsum : (∑ g ∈ b, B g) + 32 * (∑ g ∈ f, C g) < D := by
    have h' : ((∑ g ∈ b, B g) + 32 * ∑ g ∈ f, C g) / D < 1 := by linarith
    exact (div_lt_one hD).mp h'
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_contra! hu
    have h₁ : 1 ≤ A i := valueMark_detect _ _ _ (hz i hi) hu
    have h₂ := Finset.single_le_sum hA hi
    have h₃ := div_nonneg (add_nonneg hB' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hC')) hD.le
    linarith only [h₁, h₂, h₃, hsmall]
  · intro g hg
    by_contra! hv
    have h₁ : D ≤ B g := (load_exceeds_marker n h hv).trans (loadMark_lower s _ (hd g hg))
    have h₂ := Finset.single_le_sum hB hg
    linarith only [h₁, h₂, hsum, hC']
  · let t := f.filter (fun g => (congestionSC n h : ℝ) < ∑ i ∈ s, e g i)
    have ht : (∑ g ∈ t, w g) * D ≤ ∑ g ∈ f, C g := by
      rw [Finset.sum_mul]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (show t ⊆ f from Finset.filter_subset _ f) (fun g hg _ => hC g hg))
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨hg, hl⟩ := Finset.mem_filter.mp hg
      exact mul_le_mul_of_nonneg_left
        ((load_exceeds_marker n h hl).trans (loadMark_lower s _ (he g hg))) (hw g hg)
    change (∑ g ∈ t, w g) < 1/32
    exact lt_of_mul_lt_mul_right (by linarith only [ht, hsum, hB']) hD.le

end SantaClaus
