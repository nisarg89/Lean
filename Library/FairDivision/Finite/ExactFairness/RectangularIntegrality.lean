import FairDivision.Finite.ExactFairness.SlotWelfare
import FairDivision.Finite.ExpectedValue

/-!
# Integral optimum of the rectangular balanced assignment polytope

Birkhoff's theorem, together with the support and projection lemmas, gives
a balanced integral allocation at least as good as any feasible fractional
point for every linear welfare objective.
-/

set_option autoImplicit false

namespace FairDivision

open Matrix

/-- Slot welfare commutes with finite convex combinations of matrices. -/
theorem slotWeightedWelfare_sum_smul {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    {α : Type*} [Fintype α]
    (p : α → ℝ)
    (M : α → Matrix (AssignmentSlot n m) (AssignmentSlot n m) ℝ) :
    slotWeightedWelfare hn v w (∑ a, p a • M a) =
      ∑ a, p a * slotWeightedWelfare hn v w (M a) := by
  let e := assignmentColumnEquiv n m hn
  have hinner (i : Fin n) (g : Fin m) :
      (∑ slot : Fin (m / n) ⊕ Unit,
        ∑ a : α, p a * M a (i, slot) (e (.inl g))) =
      ∑ a : α, p a *
        (∑ slot : Fin (m / n) ⊕ Unit,
          M a (i, slot) (e (.inl g))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  simp only [slotWeightedWelfare, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  calc
    (∑ i : Fin n, ∑ g : Fin m,
      w i * v i g *
        (∑ slot : Fin (m / n) ⊕ Unit,
          ∑ a : α, p a * M a (i, slot) (e (.inl g)))) =
      ∑ i : Fin n, ∑ g : Fin m, ∑ a : α,
        p a * (w i * v i g *
          (∑ slot : Fin (m / n) ⊕ Unit,
            M a (i, slot) (e (.inl g)))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      rw [hinner i g, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ i : Fin n, ∑ a : α, ∑ g : Fin m,
        p a * (w i * v i g *
          (∑ slot : Fin (m / n) ⊕ Unit,
            M a (i, slot) (e (.inl g)))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ a : α, ∑ i : Fin n, ∑ g : Fin m,
        p a * (w i * v i g *
          (∑ slot : Fin (m / n) ⊕ Unit,
            M a (i, slot) (e (.inl g)))) := Finset.sum_comm
    _ = ∑ a : α, p a *
        (∑ i : Fin n, ∑ g : Fin m,
          w i * v i g *
            (∑ slot : Fin (m / n) ⊕ Unit,
              M a (i, slot) (e (.inl g)))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

/-- General rectangular transportation integrality for the balanced
fractional polytope: some balanced integral allocation weakly dominates
any feasible point for every weighted additive welfare objective. -/
theorem exists_balanced_integral_welfare_ge {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (x : Fin n → Fin m → ℝ) (hx : IsBalancedFractional x) :
    ∃ A : Allocation n m, IsBalanced A ∧
      Optimization.weightedWelfare v w x ≤
        Optimization.weightedWelfare v w (integralFractional A) := by
  obtain ⟨p, hp, hpsum, hpdecomp⟩ :=
    exists_slot_perm_decomposition hn x hx
  have hmean :
      (∑ σ : Equiv.Perm (AssignmentSlot n m),
        p σ * slotWeightedWelfare hn v w (σ.permMatrix ℝ)) =
      Optimization.weightedWelfare v w x := by
    rw [← slotWeightedWelfare_sum_smul hn v w p
      (fun σ : Equiv.Perm (AssignmentSlot n m) => σ.permMatrix ℝ),
      hpdecomp]
    exact slotWeightedWelfare_expanded hn v w x hx
  obtain ⟨σ, _, hpos, hge⟩ := weighted_average_exists_ge_pos
    (Finset.univ : Finset (Equiv.Perm (AssignmentSlot n m)))
    p (fun σ => slotWeightedWelfare hn v w (σ.permMatrix ℝ))
    (Optimization.weightedWelfare v w x)
    (by intro σ _; exact hp σ) (by simpa using hpsum) hmean
  refine ⟨slotPermAllocation hn σ,
    slotPermAllocation_balanced hn σ
      (positive_weight_perm_respects_dummy hn x p hp hpdecomp σ hpos), ?_⟩
  simpa only [slotWeightedWelfare_perm] using hge

end FairDivision
