import FairDivision.Finite.ProjectedAllocation
import FairDivision.Computation.Optimization.Convexity.Welfare

/-!
# Weighted welfare of a slot assignment

Only real columns contribute welfare; dummy columns have zero value. This
functional connects the Birkhoff decomposition to the original fractional
allocation and the projected integral allocations.
-/

set_option autoImplicit false

namespace FairDivision

open Matrix

/-- Weighted real-item welfare of a square slot matrix. -/
noncomputable def slotWeightedWelfare {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (M : Matrix (AssignmentSlot n m) (AssignmentSlot n m) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ g : Fin m,
    w i * v i g *
      (∑ slot : Fin (m / n) ⊕ Unit,
        M (i, slot) (assignmentColumnEquiv n m hn (.inl g)))

/-- The square expansion retains exactly the original weighted welfare. -/
theorem slotWeightedWelfare_expanded {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (x : Fin n → Fin m → ℝ) (hx : IsBalancedFractional x) :
    slotWeightedWelfare hn v w (squareExpandedMatrix hn x) =
      Optimization.weightedWelfare v w x := by
  simp only [slotWeightedWelfare, squareExpandedMatrix,
    Equiv.symm_apply_apply]
  simp_rw [expanded_real_agent_sum x hx]
  simp only [Optimization.weightedWelfare, fractionalValue, Finset.mul_sum]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- One real-item column in a permutation contributes to exactly its
projected agent. -/
theorem slotPermAllocation_indicator {n m : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (AssignmentSlot n m))
    (i : Fin n) (g : Fin m) :
    (∑ slot : Fin (m / n) ⊕ Unit,
      σ.permMatrix ℝ (i, slot)
        (assignmentColumnEquiv n m hn (.inl g))) =
      integralFractional (slotPermAllocation hn σ) i g := by
  let c := assignmentColumnEquiv n m hn (.inl g)
  have hentry (slot : Fin (m / n) ⊕ Unit) :
      σ.permMatrix ℝ (i, slot) c =
        if σ (i, slot) = c then (1 : ℝ) else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, eq_comm]
  trans (∑ slot : Fin (m / n) ⊕ Unit,
      if σ (i, slot) = c then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl (fun slot _ => hentry slot)
  · change (∑ slot : Fin (m / n) ⊕ Unit,
        if σ (i, slot) = c then (1 : ℝ) else 0) =
      if (σ.symm c).1 = i then 1 else 0
    have hiff (u : Fin (m / n) ⊕ Unit) :
        σ (i, u) = c ↔ (i, u) = σ.symm c := by
      constructor
      · intro h
        simpa using congrArg σ.symm h
      · intro h
        simpa using congrArg σ h
    have hsum :
        (∑ u : Fin (m / n) ⊕ Unit,
          if σ (i, u) = c then (1 : ℝ) else 0) =
        ∑ u : Fin (m / n) ⊕ Unit,
          if (i, u) = σ.symm c then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [hiff u]
    rw [hsum]
    cases hs : σ.symm c with
    | mk j slot =>
      by_cases hij : j = i
      · subst j
        simp [hs, Prod.mk.injEq]
      · simp [Prod.mk.injEq, hij, Ne.symm hij]

/-- At a permutation, slot welfare is the welfare of its projected
integral allocation. -/
theorem slotWeightedWelfare_perm {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (σ : Equiv.Perm (AssignmentSlot n m)) :
    slotWeightedWelfare hn v w (σ.permMatrix ℝ) =
      Optimization.weightedWelfare v w
        (integralFractional (slotPermAllocation hn σ)) := by
  simp only [slotWeightedWelfare, Optimization.weightedWelfare,
    fractionalValue]
  simp_rw [slotPermAllocation_indicator hn σ, Finset.mul_sum]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro g _
  ring

end FairDivision
