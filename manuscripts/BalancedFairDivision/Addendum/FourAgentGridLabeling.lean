import BalancedFairDivision.Addendum.FourAgentGridCompact
import BalancedFairDivision.Addendum.FourAgentSignedAxes

/-! Sample an equivariant torus map on a fine cube grid. -/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.BF.Addendum.FourAgentObstruction

open FourAgentTorusAssembly FourAgentObstructionModel FourAgentParityModel Label

/-- On the top face, reverse the priority of the two child coordinates. -/
noncomputable def gridLabel (f : ThreeTorus → Fin 3 → ℝ) (N : ℕ) : Grid :=
  fun i j k =>
    if k = N then swapParent (signedMaximum (parentAction (GridValues f N i j k)))
    else signedMaximum (GridValues f N i j k)

private theorem parentAction_twice (v : Fin 3 → ℝ) : parentAction (parentAction v) = v := by
  funext i
  fin_cases i
  · change -(-v 0) = v 0
    exact neg_neg _
  · rfl
  · rfl

private theorem parentAction_left (v : Fin 3 → ℝ) :
    parentAction (leftAction v) = rightAction (parentAction v) := by
  funext i
  fin_cases i <;> rfl

private theorem parentAction_right (v : Fin 3 → ℝ) :
    parentAction (rightAction v) = leftAction (parentAction v) := by
  funext i
  fin_cases i <;> rfl

private theorem parentAction_nonzero (v : Fin 3 → ℝ) (h : v ≠ 0) : parentAction v ≠ 0 := by
  intro hz
  apply h
  rw [← parentAction_twice v, hz]
  funext i
  fin_cases i
  · exact neg_zero
  · rfl
  · rfl

private theorem parentAction_norm (v : Fin 3 → ℝ) : ‖parentAction v‖ = ‖v‖ := by
  have hle (w : Fin 3 → ℝ) : ‖parentAction w‖ ≤ ‖w‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
    intro i
    fin_cases i
    · change ‖-w 0‖ ≤ ‖w‖
      rw [norm_neg]
      exact norm_le_pi_norm w 0
    · exact norm_le_pi_norm w 2
    · exact norm_le_pi_norm w 1
  refine le_antisymm (hle v) ?_
  simpa only [parentAction_twice] using hle (parentAction v)

private theorem parent_component (v : Fin 3 → ℝ) (a : Label) :
    labelComponent v (swapParent a) = labelComponent (parentAction v) a := by
  cases a
  · rfl
  · change v 0 = -(-v 0)
    exact (neg_neg _).symm
  · rfl
  · rfl
  · rfl
  · rfl

theorem gridLabel_component_eq_norm (f : ThreeTorus → Fin 3 → ℝ) (N i j k : ℕ) :
    labelComponent (GridValues f N i j k) (gridLabel f N i j k) =
      ‖GridValues f N i j k‖ := by
  unfold gridLabel
  split
  · rw [parent_component, signedMaximum_component_eq_norm, parentAction_norm]
  · exact signedMaximum_component_eq_norm _

private theorem left_boundary_values (f : ThreeTorus → Fin 3 → ℝ) {N : ℕ} (hN : 0 < N)
    (h : ∀ x, f (leftShift x) = leftAction (f x)) (j k : ℕ) :
    GridValues f N N j k = leftAction (GridValues f N 0 j k) := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold GridValues
  rw [← h]
  simp [leftShift, div_self hn]

private theorem right_boundary_values (f : ThreeTorus → Fin 3 → ℝ) {N : ℕ} (hN : 0 < N)
    (h : ∀ x, f (rightShift x) = rightAction (f x)) (i k : ℕ) :
    GridValues f N i N k = rightAction (GridValues f N i 0 k) := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold GridValues
  rw [← h]
  simp [rightShift, div_self hn]

private theorem parent_boundary_values (f : ThreeTorus → Fin 3 → ℝ) {N : ℕ} (hN : 0 < N)
    (h : ∀ x, f (parentShift x) = parentAction (f x)) (i j : ℕ) :
    GridValues f N i j N = parentAction (GridValues f N j i 0) := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold GridValues
  rw [← h]
  simp [parentShift, div_self hn]

private theorem swapParent_flipRight (p : Label) :
    swapParent (flipRight p) = flipLeft (swapParent p) := by cases p <;> rfl

private theorem swapParent_flipLeft (p : Label) :
    swapParent (flipLeft p) = flipRight (swapParent p) := by cases p <;> rfl

private theorem gridLabel_boundaryMatching (f : ThreeTorus → Fin 3 → ℝ)
    (h0 : ∀ x, f x ≠ 0) {N : ℕ} (hN : 0 < N)
    (hleft : ∀ x, f (leftShift x) = leftAction (f x))
    (hright : ∀ x, f (rightShift x) = rightAction (f x))
    (hparent : ∀ x, f (parentShift x) = parentAction (f x)) :
    BoundaryMatching N (gridLabel f N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j _ k _
    have hv : GridValues f N 0 j k ≠ 0 := h0 _
    unfold gridLabel
    rw [left_boundary_values f hN hleft]
    by_cases hk : k = N
    · rw [if_pos hk, if_pos hk, parentAction_left,
        signedMaximum_flipRight _ (parentAction_nonzero _ hv), swapParent_flipRight]
    · rw [if_neg hk, if_neg hk, signedMaximum_flipLeft _ hv]
  · intro i _ k _
    have hv : GridValues f N i 0 k ≠ 0 := h0 _
    unfold gridLabel
    rw [right_boundary_values f hN hright]
    by_cases hk : k = N
    · rw [if_pos hk, if_pos hk, parentAction_right,
        signedMaximum_flipLeft _ (parentAction_nonzero _ hv), swapParent_flipLeft]
    · rw [if_neg hk, if_neg hk, signedMaximum_flipRight _ hv]
  · intro i _ j _
    unfold gridLabel
    rw [if_pos rfl, if_neg (Nat.ne_of_lt hN), parent_boundary_values f hN hparent,
      parentAction_twice]

theorem exists_grid_labeling (f : C(ThreeTorus, Fin 3 → ℝ)) (h0 : ∀ x, f x ≠ 0)
    (hleft : ∀ x, f (leftShift x) = leftAction (f x))
    (hright : ∀ x, f (rightShift x) = rightAction (f x))
    (hparent : ∀ x, f (parentShift x) = parentAction (f x)) :
    ∃ (N : ℕ) (g : Grid), 0 < N ∧ CellCompatible N g ∧ BoundaryMatching N g := by
  obtain ⟨N, δ, hN, hδ, hbound, hnear⟩ := grid_width_exists f h0
  refine ⟨N, gridLabel f N, hN, ?_, gridLabel_boundaryMatching f h0 hN hleft hright hparent⟩
  intro i hi j hj k hk a b c d e g
  have bound₁ : δ ≤ ‖GridValues f N (i + a) (j + b) (k + c)‖ :=
    hbound _ (by have := a.isLt; omega) _ (by have := b.isLt; omega) _ (by have := c.isLt; omega)
  have bound₂ : δ ≤ ‖GridValues f N (i + d) (j + e) (k + g)‖ :=
    hbound _ (by have := d.isLt; omega) _ (by have := e.isLt; omega) _ (by have := g.isLt; omega)
  apply compatible_of_coord_dist_lt
    (GridValues f N (i + a) (j + b) (k + c)) (GridValues f N (i + d) (j + e) (k + g))
    _ _ δ
  · rw [gridLabel_component_eq_norm]
    exact bound₁
  · rw [gridLabel_component_eq_norm]
    exact bound₂
  · exact hδ
  · exact hnear i hi j hj k hk a b c d e g

end FairDivision.BF.Addendum.FourAgentObstruction
