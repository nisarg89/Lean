import SantaClaus.Algorithm.TreeMoments

/-! The weighted moment induction, with separate initial and deeper coin probabilities. -/
noncomputable section
namespace SantaClaus
variable {ι : Type*}

theorem child_moment_bound (s : Finset ι) (a : ι → DualNumber ℝ) (U ρ q : ι → ℝ)
    {d u w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : d + ∑ i ∈ s, ρ i * U i ≤ u) (hu' : u ≤ 3)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) {h : ℕ}
    (ha : ∀ i ∈ s, MomentBound h (q i) (a i) ∧ (a i).fst ≤ 1 + U i/8) :
    let F := nodeMoment d w * (∏ i ∈ s, keepMoment (ρ i / 4) (a i))
    MomentBound (h+1) (w + ∑ i ∈ s, ρ i / 4 * q i) F ∧ F.fst ≤ 1 + u/8 := by
  have hf := child_moment_fst s a U ρ (w := w) hd hu hu' hρ
    (fun i hi => ⟨(ha i hi).1.1, (ha i hi).2⟩)
  have hp := productBound_prod s h (fun i => keepMoment (ρ i / 4) (a i))
    (fun i => ρ i / 4 * q i)
    (fun i hi => keepMoment_bound (ha i hi).1 (div_nonneg (hρ i hi) (by norm_num)))
  exact ⟨productBound_finish (productBound_mul (nodeMoment_bound h hd hw) hp)
    (hf.trans (by linarith)), hf⟩

theorem root_moment_bound (s : Finset ι) (a : ι → DualNumber ℝ) (U p q : ι → ℝ)
    (hu : ∑ i ∈ s, p i * U i ≤ 2) (hp : ∀ i ∈ s, 0 ≤ p i) {h : ℕ}
    (ha : ∀ i ∈ s, MomentBound h (q i) (a i) ∧ (a i).fst ≤ 1 + U i/8) :
    let F := ∏ i ∈ s, keepMoment (p i) (a i)
    MomentBound (h+1) (∑ i ∈ s, p i * q i) F ∧ F.fst ≤ 2 := by
  have hf := root_moment_fst s a U p hu hp
    (fun i hi => ⟨(ha i hi).1.1, (ha i hi).2⟩)
  have hm := productBound_prod s h (fun i => keepMoment (p i) (a i))
    (fun i => p i * q i) (fun i hi => keepMoment_bound (ha i hi).1 (hp i hi))
  exact ⟨productBound_finish hm hf, hf⟩

end SantaClaus
