import FairDivision.Topology.ThreeTorusObstruction.Action
import FairDivision.Topology.ThreeTorusObstruction.Parity.Model

/-! Signed-axis choices for the sampled torus map. -/

set_option autoImplicit false

namespace FairDivision.Topology.ThreeTorusObstruction

open FairDivision.Topology.ThreeTorusObstruction.Parity Label

def labelComponent (v : Fin 3 → ℝ) : Label → ℝ
  | parentPos => v 0
  | parentNeg => -v 0
  | leftPos => v 1
  | leftNeg => -v 1
  | rightPos => v 2
  | rightNeg => -v 2

/-- Prefer the parent coordinate on a tie, then the left child. -/
noncomputable def signedMaximum (v : Fin 3 → ℝ) : Label :=
  if |v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0| then
    if 0 ≤ v 0 then parentPos else parentNeg
  else if |v 2| ≤ |v 1| then
    if 0 ≤ v 1 then leftPos else leftNeg
  else
    if 0 ≤ v 2 then rightPos else rightNeg

private theorem norm_eq_abs_of_coordinate_max (v : Fin 3 → ℝ) (j : Fin 3)
    (hj : ∀ i, |v i| ≤ |v j|) : ‖v‖ = |v j| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 ?_) ?_
  · intro i
    simpa only [Real.norm_eq_abs] using hj i
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j

private theorem parent_maximum (v : Fin 3 → ℝ)
    (h : |v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0|) : ‖v‖ = |v 0| := by
  apply norm_eq_abs_of_coordinate_max
  intro j
  fin_cases j
  · exact le_rfl
  · exact h.1
  · exact h.2

private theorem left_maximum (v : Fin 3 → ℝ)
    (h : ¬ (|v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0|)) (h' : |v 2| ≤ |v 1|) : ‖v‖ = |v 1| := by
  apply norm_eq_abs_of_coordinate_max
  intro j
  fin_cases j
  · by_contra! h₀
    exact h ⟨h₀.le, h'.trans h₀.le⟩
  · exact le_rfl
  · exact h'

private theorem right_maximum (v : Fin 3 → ℝ)
    (h : ¬ (|v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0|)) (h' : ¬ |v 2| ≤ |v 1|) : ‖v‖ = |v 2| := by
  apply norm_eq_abs_of_coordinate_max
  intro j
  fin_cases j
  · by_contra! h₀
    exact h ⟨(le_of_not_ge h').trans h₀.le, h₀.le⟩
  · exact le_of_not_ge h'
  · exact le_rfl

theorem signedMaximum_component_eq_norm (v : Fin 3 → ℝ) :
    labelComponent v (signedMaximum v) = ‖v‖ := by
  unfold signedMaximum
  split
  · rename_i h
    rw [parent_maximum v h]
    split
    · exact (abs_of_nonneg ‹0 ≤ v 0›).symm
    · exact (abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ v 0›)).symm
  · rename_i h
    split
    · rename_i h'
      rw [left_maximum v h h']
      split
      · exact (abs_of_nonneg ‹0 ≤ v 1›).symm
      · exact (abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ v 1›)).symm
    · rename_i h'
      rw [right_maximum v h h']
      split
      · exact (abs_of_nonneg ‹0 ≤ v 2›).symm
      · exact (abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ v 2›)).symm

theorem signedMaximum_flipLeft (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    signedMaximum (leftAction v) = flipLeft (signedMaximum v) := by
  have h0 : leftAction v 0 = v 0 := rfl
  have h1 : leftAction v 1 = -v 1 := rfl
  have h2 : leftAction v 2 = v 2 := rfl
  unfold signedMaximum
  rw [h0, h1, h2, abs_neg]
  split
  · split <;> rfl
  · rename_i hP
    split
    · rename_i hL
      have hn : v 1 ≠ 0 := by
        have hp := norm_pos_iff.mpr hv
        rw [left_maximum v hP hL] at hp
        exact abs_pos.mp hp
      by_cases hsgn : 0 ≤ v 1
      · have hneg : ¬ 0 ≤ -v 1 := by exact not_le.mpr (neg_lt_zero.mpr (lt_of_le_of_ne hsgn hn.symm))
        simp [hsgn, hneg, flipLeft]
      · have hneg : 0 ≤ -v 1 := neg_nonneg.mpr (le_of_not_ge hsgn)
        simp [hsgn, hneg, flipLeft]
    · split <;> rfl

theorem signedMaximum_flipRight (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    signedMaximum (rightAction v) = flipRight (signedMaximum v) := by
  have h0 : rightAction v 0 = v 0 := rfl
  have h1 : rightAction v 1 = v 1 := rfl
  have h2 : rightAction v 2 = -v 2 := rfl
  unfold signedMaximum
  rw [h0, h1, h2, abs_neg]
  split
  · split <;> rfl
  · rename_i hP
    split
    · split <;> rfl
    · rename_i hR
      have hn : v 2 ≠ 0 := by
        have hp := norm_pos_iff.mpr hv
        rw [right_maximum v hP hR] at hp
        exact abs_pos.mp hp
      by_cases hsgn : 0 ≤ v 2
      · have hneg : ¬ 0 ≤ -v 2 := by exact not_le.mpr (neg_lt_zero.mpr (lt_of_le_of_ne hsgn hn.symm))
        simp [hsgn, hneg, flipRight]
      · have hneg : 0 ≤ -v 2 := neg_nonneg.mpr (le_of_not_ge hsgn)
        simp [hsgn, hneg, flipRight]

theorem compatible_of_coord_dist_lt (u v : Fin 3 → ℝ) (a b : Label) (δ : ℝ)
    (hu : δ ≤ labelComponent u a) (hv : δ ≤ labelComponent v b)
    (hδ : 0 < δ) (hd : dist u v < δ) : Compatible a b := by
  have hdist (i : Fin 3) : -δ < u i - v i ∧ u i - v i < δ := by
    apply abs_lt.mp
    simpa only [Real.dist_eq] using (dist_pi_lt_iff hδ).1 hd i
  cases a <;> cases b <;>
    simp only [Compatible, axis, Label.noConfusion, ne_eq, not_true_eq_false,
      false_or, labelComponent] at hu hv ⊢ <;>
      first | decide | linarith [(hdist 0).1, (hdist 0).2,
        (hdist 1).1, (hdist 1).2, (hdist 2).1, (hdist 2).2]

end FairDivision.Topology.ThreeTorusObstruction
