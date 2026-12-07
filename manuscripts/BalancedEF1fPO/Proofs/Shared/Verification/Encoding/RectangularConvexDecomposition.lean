import FairDivision.Finite.ExactFairness.SlotWelfare
import FairDivision.Finite.RectangularBirkhoff

/-!
# A balanced fractional allocation as a finite integral mixture

The rectangular slot expansion and Birkhoff decomposition already appear in
the FE existence certificate. Here their coordinate identity is exposed for
the Section 4 utility-space gap argument. Only permutations with positive
Birkhoff coefficient need be balanced after projection.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Matrix

/-- The real-item coordinates of the Birkhoff decomposition are exactly the
convex combination of projected integral allocations. -/
theorem fractional_eq_slotPerm_mixture {n m : ℕ}
    (hn : 0 < n) (x : Fin n → Fin m → ℝ)
    (hx : IsBalancedFractional x)
    (w : Equiv.Perm (AssignmentSlot n m) → ℝ)
    (hdecomp : (∑ σ, w σ • σ.permMatrix ℝ) =
      squareExpandedMatrix hn x) :
    x = ∑ σ : Equiv.Perm (AssignmentSlot n m),
      w σ • integralFractional (slotPermAllocation hn σ) := by
  funext i g
  have hentry := congrArg
    (fun M : Matrix (AssignmentSlot n m) (AssignmentSlot n m) ℝ =>
      ∑ slot : Fin (m / n) ⊕ Unit,
        M (i, slot) (assignmentColumnEquiv n m hn (.inl g)))
    hdecomp
  have hleft :
      (∑ slot : Fin (m / n) ⊕ Unit,
        squareExpandedMatrix hn x (i, slot)
          (assignmentColumnEquiv n m hn (.inl g))) = x i g := by
    simpa [squareExpandedMatrix] using expanded_real_agent_sum x hx i g
  calc
    x i g = ∑ slot : Fin (m / n) ⊕ Unit,
        squareExpandedMatrix hn x (i, slot)
          (assignmentColumnEquiv n m hn (.inl g)) := hleft.symm
    _ = ∑ slot : Fin (m / n) ⊕ Unit,
          ∑ σ : Equiv.Perm (AssignmentSlot n m),
            w σ * σ.permMatrix ℝ (i, slot)
              (assignmentColumnEquiv n m hn (.inl g)) := by
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hentry.symm
    _ = ∑ σ : Equiv.Perm (AssignmentSlot n m),
          w σ *
            (∑ slot : Fin (m / n) ⊕ Unit,
              σ.permMatrix ℝ (i, slot)
                (assignmentColumnEquiv n m hn (.inl g))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
    _ = ∑ σ : Equiv.Perm (AssignmentSlot n m),
          w σ * integralFractional (slotPermAllocation hn σ) i g := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [slotPermAllocation_indicator hn σ]
    _ = (∑ σ : Equiv.Perm (AssignmentSlot n m),
          w σ • integralFractional (slotPermAllocation hn σ)) i g := by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]


/-- Agent utility is linear in the projected Birkhoff mixture. The projected
permutations with zero coefficient may be unbalanced; they contribute nothing. -/
theorem fractionalValue_slotPerm_mixture {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (hx : IsBalancedFractional x)
    (w : Equiv.Perm (AssignmentSlot n m) → ℝ)
    (hdecomp : (∑ σ, w σ • σ.permMatrix ℝ) =
      squareExpandedMatrix hn x) (i : Fin n) :
    fractionalValue v x i =
      ∑ σ : Equiv.Perm (AssignmentSlot n m),
        w σ * additiveValue v i (bundle (slotPermAllocation hn σ) i) := by
  rw [fractional_eq_slotPerm_mixture hn x hx w hdecomp]
  unfold fractionalValue
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ g : Fin m,
      (∑ σ : Equiv.Perm (AssignmentSlot n m),
        w σ * integralFractional (slotPermAllocation hn σ) i g) * v i g) =
      ∑ σ : Equiv.Perm (AssignmentSlot n m), w σ *
        (∑ g : Fin m,
          integralFractional (slotPermAllocation hn σ) i g * v i g) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ σ : Equiv.Perm (AssignmentSlot n m),
          w σ * additiveValue v i (bundle (slotPermAllocation hn σ) i) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← fractionalValue_integral]
      rfl

/-- Every projected allocation occurring with positive coefficient in the
Birkhoff mixture is balanced. -/
theorem positive_slotPerm_balanced {n m : ℕ}
    (hn : 0 < n) (x : Fin n → Fin m → ℝ)
    (w : Equiv.Perm (AssignmentSlot n m) → ℝ)
    (hw : ∀ σ, 0 ≤ w σ)
    (hdecomp : (∑ σ, w σ • σ.permMatrix ℝ) =
      squareExpandedMatrix hn x)
    (σ : Equiv.Perm (AssignmentSlot n m)) (hσ : 0 < w σ) :
    IsBalanced (slotPermAllocation hn σ) :=
  slotPermAllocation_balanced hn σ
    (positive_weight_perm_respects_dummy hn x w hw hdecomp σ hσ)

end FairDivision.FE
