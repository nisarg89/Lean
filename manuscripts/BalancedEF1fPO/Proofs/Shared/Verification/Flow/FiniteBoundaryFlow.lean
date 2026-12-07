import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteFlowConsolidation
import FairDivision.Computation.Optimization.Flow.BoundaryFlowBounds

/-!
# Positive finite-slack divergence on a missing simplex coordinate

The Section 4 flow subtracts `4δ` from each positive-part argument. A
selected outgoing edge can lose at most `4δ`, while every incoming edge
can only decrease. The Section 3 swap bounds therefore give a strict
boundary label whenever the same margin has `4δ` of extra room.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Shifted fairness flow is at most its unshifted counterpart. -/
theorem shiftedFairnessFlow_le_fairnessFlow {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ δ : ℝ) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i j : Fin n) :
    shiftedFairnessFlow (simplexWeights ρ w)
      (fun X i j => fairnessResidual hn hmn v X i j)
      γ δ A i j ≤
    fairnessFlow hn hmn v ρ γ A w i j := by
  by_cases hij : i = j
  · subst j
    simp [shiftedFairnessFlow, fairnessFlow]
  · simp only [shiftedFairnessFlow, fairnessFlow, hij, ite_false]
    apply max_le
    · have hx := le_max_left
        (simplexWeights ρ w i * fairnessResidual hn hmn v A i j +
          γ * (simplexWeights ρ w j - simplexWeights ρ w i)) (0 : ℝ)
      linarith
    · exact le_max_right _ _

/-- One outgoing edge loses no more than the deliberately subtracted
`4δ`. -/
theorem fairnessFlow_le_shiftedFairnessFlow_add {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ δ : ℝ) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i j : Fin n) :
    fairnessFlow hn hmn v ρ γ A w i j ≤
      shiftedFairnessFlow (simplexWeights ρ w)
        (fun X i j => fairnessResidual hn hmn v X i j)
        γ δ A i j + 4 * δ := by
  by_cases hij : i = j
  · subst j
    simp [shiftedFairnessFlow, fairnessFlow]
    linarith
  · simp only [shiftedFairnessFlow, fairnessFlow, hij, ite_false]
    apply max_le
    · have hx := le_max_left
        (simplexWeights ρ w i * fairnessResidual hn hmn v A i j +
          γ * (simplexWeights ρ w j - simplexWeights ρ w i) - 4 * δ)
        (0 : ℝ)
      linarith
    · have hx := le_max_right
        (simplexWeights ρ w i * fairnessResidual hn hmn v A i j +
          γ * (simplexWeights ρ w j - simplexWeights ρ w i) - 4 * δ)
        (0 : ℝ)
      linarith

/-- A missing-coordinate agent has positive divergence under the finite
margin. This is the support condition for the effective Sperner label. -/
theorem outside_shifted_divergence_positive {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ ε δ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hρUpper : (n : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n)
    (hi : w.1 i = 0)
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights ρ w) p ε A.1)
    (hmargin :
      (n : ℝ) * (ε * pricePrefixBound n m M +
        2 * ρ * valueL1Bound v) + 4 * δ <
      γ * (1 / (n : ℝ) - ρ) - 4 * ρ * valueL1Bound v) :
    0 < orderedFlowDivergence
      (shiftedFairnessFlow (simplexWeights ρ w)
        (fun X i j => fairnessResidual hn hmn v X i j) γ δ)
      A i := by
  obtain ⟨a, ha⟩ := exists_simplex_coordinate_ge_inv hn w
  have hout := outside_outgoing_flow_ge hn hmn v ρ γ
    hρ hγ hρUpper A w i a hi ha
  have houtshift := fairnessFlow_le_shiftedFairnessFlow_add
    hn hmn v ρ γ δ hδ A w i a
  let F := shiftedFairnessFlow (simplexWeights ρ w)
    (fun X i j => fairnessResidual hn hmn v X i j) γ δ
  have houtsum : F A i a ≤ ∑ j : Fin n, F A i j :=
    Finset.single_le_sum
      (fun j _ => shiftedFairnessFlow_nonneg
        (simplexWeights ρ w)
        (fun X i j => fairnessResidual hn hmn v X i j)
        γ δ A i j)
      (Finset.mem_univ a)
  let C : ℝ := ε * pricePrefixBound n m M +
    2 * ρ * valueL1Bound v
  have hCnon : 0 ≤ C := by
    dsimp [C]
    have hprefix := pricePrefixBound_nonneg n m M hM
    have hV := valueL1Bound_nonneg v
    positivity
  have hincoming (k : Fin n) : F A k i ≤ C := by
    calc
      F A k i ≤ fairnessFlow hn hmn v ρ γ A w k i :=
        shiftedFairnessFlow_le_fairnessFlow
          hn hmn v ρ γ δ hδ A w k i
      _ ≤ C := by
        by_cases hki : k = i
        · subst k
          simp [fairnessFlow, C, hCnon]
        · exact outside_incoming_flow_le hn hmn v ρ γ ε
            hρ hγ hρUpper hε A w i k hi hki
            p M hM hp hscore
  have hinsum : (∑ k : Fin n, F A k i) ≤ (n : ℝ) * C := by
    calc
      _ ≤ ∑ _k : Fin n, C := by
        apply Finset.sum_le_sum
        intro k _
        exact hincoming k
      _ = (n : ℝ) * C := by simp
  change 0 < (∑ j : Fin n, F A i j) -
    (∑ k : Fin n, F A k i)
  dsimp [C] at hinsum
  linarith


/-- Any minimum-divergence label of a finite witness lies in the simplex
support once all missing-coordinate divergences are positive. -/
theorem minimum_shifted_divergence_has_support {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (ρ γ ε δ : ℝ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hρUpper : (n : ℝ) * ρ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n))
    (p : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ g, |p g| ≤ M)
    (hscore : IsScoreMax v (simplexWeights ρ w) p ε A.1)
    (hmargin :
      (n : ℝ) * (ε * pricePrefixBound n m M +
        2 * ρ * valueL1Bound v) + 4 * δ <
      γ * (1 / (n : ℝ) - ρ) - 4 * ρ * valueL1Bound v)
    (i : Fin n)
    (hmin : ∀ k,
      orderedFlowDivergence
        (shiftedFairnessFlow (simplexWeights ρ w)
          (fun X i j => fairnessResidual hn hmn v X i j) γ δ)
        A i ≤
      orderedFlowDivergence
        (shiftedFairnessFlow (simplexWeights ρ w)
          (fun X i j => fairnessResidual hn hmn v X i j) γ δ)
        A k) :
    w.1 i ≠ 0 := by
  let F := shiftedFairnessFlow (simplexWeights ρ w)
    (fun X i j => fairnessResidual hn hmn v X i j) γ δ
  let d : Fin n → ℝ := orderedFlowDivergence F A
  have hsum : (∑ k : Fin n, d k) = 0 :=
    sum_orderedFlowDivergence_eq_zero F A
  have hnonpos : d i ≤ 0 := by
    by_contra hnot
    have hi : 0 < d i := lt_of_not_ge hnot
    have hall (k : Fin n) : 0 < d k := lt_of_lt_of_le hi (hmin k)
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hpositive : 0 < ∑ k : Fin n, d k :=
      Finset.sum_pos (fun k _ => hall k) Finset.univ_nonempty
    linarith
  intro hi
  have hpos := outside_shifted_divergence_positive hn hmn v
    ρ γ ε δ hρ hγ hρUpper hε hδ A w i hi
    p M hM hp hscore hmargin
  exact (not_lt_of_ge hnonpos) hpos

end FairDivision.FE
