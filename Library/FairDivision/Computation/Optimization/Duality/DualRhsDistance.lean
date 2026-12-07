import FairDivision.Computation.Optimization.Duality.DualBoxCenter

/-!
# A finite bound on changes in dual right-hand sides

For two weight vectors, the sum of absolute changes in all weighted item
values bounds each individual constraint change and vanishes continuously
as the weights converge.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Total absolute change in all dual constraint right-hand sides. -/
def dualRhsDistance {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (θ θ' : Θ) : ℝ :=
  ∑ i : Fin n, ∑ g : Fin m,
    |α θ' i * v i g - α θ i * v i g|

theorem dualRhsDistance_nonneg {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (θ θ' : Θ) : 0 ≤ dualRhsDistance v α θ θ' := by
  unfold dualRhsDistance
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg (fun g _ => abs_nonneg _)

theorem dualRhsDistance_term_le {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (θ θ' : Θ) (i : Fin n) (g : Fin m) :
    |α θ' i * v i g - α θ i * v i g| ≤
      dualRhsDistance v α θ θ' := by
  have hrow : |α θ' i * v i g - α θ i * v i g| ≤
      ∑ h : Fin m, |α θ' i * v i h - α θ i * v i h| :=
    Finset.single_le_sum
      (f := fun h : Fin m =>
        |α θ' i * v i h - α θ i * v i h|)
      (fun h _ => abs_nonneg _) (Finset.mem_univ g)
  have htotal :
      (∑ h : Fin m, |α θ' i * v i h - α θ i * v i h|) ≤
        dualRhsDistance v α θ θ' := by
    unfold dualRhsDistance
    exact Finset.single_le_sum
      (f := fun j : Fin n =>
        ∑ h : Fin m, |α θ' j * v j h - α θ j * v j h|)
      (fun j _ => Finset.sum_nonneg
        (fun h _ => abs_nonneg (α θ' j * v j h - α θ j * v j h)))
      (Finset.mem_univ i)
  exact hrow.trans htotal

@[simp] theorem dualRhsDistance_self {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (θ : Θ) : dualRhsDistance v α θ θ = 0 := by
  simp [dualRhsDistance]

theorem dualRhsDistance_continuous {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hα : ∀ i, Continuous (fun θ => α θ i)) (θ : Θ) :
    Continuous (fun θ' => dualRhsDistance v α θ θ') := by
  unfold dualRhsDistance
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro g _
  exact (((hα i).mul continuous_const).sub continuous_const).abs

/-- The mixing fraction used to repair a perturbed feasible point. -/
noncomputable def dualMixRatio (ε : ℝ) : ℝ := ε / (1 + ε)

theorem dualMixRatio_nonneg (ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ dualMixRatio ε := by
  unfold dualMixRatio
  exact div_nonneg hε (by linarith)

theorem dualMixRatio_le_one (ε : ℝ) (hε : 0 ≤ ε) :
    dualMixRatio ε ≤ 1 := by
  unfold dualMixRatio
  apply (div_le_iff₀ (by linarith : 0 < 1 + ε)).mpr
  linarith

theorem dualMixRatio_balance (ε : ℝ) (hε : 0 ≤ ε) :
    (1 - dualMixRatio ε) * ε = dualMixRatio ε := by
  have hden : 1 + ε ≠ 0 := by linarith
  unfold dualMixRatio
  field_simp [hden]
  ring

end FairDivision.Optimization
