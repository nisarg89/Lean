import Algorithms.Complexity.WordPrograms.HardnessNatTransportation
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReplicatedPOCore
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Floor-and-complete rounding for replicated goods

Given a doubly stochastic source allocation, multiply all entries by `Q`,
round each down, and fill the integer row and column deficits using the
transportation theorem. Because source values lie in `[0,1]`, an agent loses
at most one unit of utility per original good. This follows the manuscript's
proof of `lem:replicated-integral-po`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Entrywise lower integer rounding of `Q` copies. -/
noncomputable def flooredCopies {A : ℕ} (Q : ℕ)
    (y : Fin A → Fin A → ℝ) (i g : Fin A) : ℕ :=
  ⌊(Q : ℝ) * y i g⌋₊

/-- The rounded count never exceeds its fractional target. -/
theorem flooredCopies_le {A Q : ℕ}
    (y : Fin A → Fin A → ℝ) (hy : ∀ i g, 0 ≤ y i g)
    (i g : Fin A) :
    (flooredCopies Q y i g : ℝ) ≤ Q * y i g := by
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hy i g))

/-- The entrywise rounding error is strictly less than one copy. -/
theorem flooredCopies_lt_add_one {A Q : ℕ}
    (y : Fin A → Fin A → ℝ) (i g : Fin A) :
    Q * y i g < (flooredCopies Q y i g : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

/-- Every floored row total is at most the copied quota. -/
theorem flooredCopies_row_le {A Q : ℕ}
    (y : Fin A → Fin A → ℝ) (hy : IsMatchingFractional y)
    (i : Fin A) :
    ∑ g : Fin A, flooredCopies Q y i g ≤ Q := by
  have hreal : ((∑ g : Fin A, flooredCopies Q y i g : ℕ) : ℝ) ≤ Q := by
    rw [Nat.cast_sum]
    calc
      (∑ g : Fin A, (flooredCopies Q y i g : ℝ)) ≤
          ∑ g : Fin A, Q * y i g := by
        exact Finset.sum_le_sum (fun g _ => flooredCopies_le (Q := Q) y hy.1 i g)
      _ = Q := by rw [← Finset.mul_sum, hy.2.1 i, mul_one]
  exact_mod_cast hreal

/-- Every floored column total is at most its copied supply. -/
theorem flooredCopies_column_le {A Q : ℕ}
    (y : Fin A → Fin A → ℝ) (hy : IsMatchingFractional y)
    (g : Fin A) :
    ∑ i : Fin A, flooredCopies Q y i g ≤ Q := by
  have hreal : ((∑ i : Fin A, flooredCopies Q y i g : ℕ) : ℝ) ≤ Q := by
    rw [Nat.cast_sum]
    calc
      (∑ i : Fin A, (flooredCopies Q y i g : ℝ)) ≤
          ∑ i : Fin A, Q * y i g := by
        exact Finset.sum_le_sum (fun i _ => flooredCopies_le (Q := Q) y hy.1 i g)
      _ = Q := by rw [← Finset.mul_sum, hy.2.2 g, mul_one]
  exact_mod_cast hreal

/-- Flooring loses at most `A` utility in each row before the nonnegative
transportation completion is added. -/
theorem flooredCopies_utility_loss {A Q : ℕ}
    (w y : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (i : Fin A) :
    Q * crossValue w y i i - A ≤
      ∑ g : Fin A, (flooredCopies Q y i g : ℝ) * w i g := by
  have hcell (g : Fin A) :
      Q * y i g * w i g ≤
        (flooredCopies Q y i g : ℝ) * w i g + 1 := by
    have hup := flooredCopies_lt_add_one (Q := Q) y i g
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hup) (hw i g).1
    nlinarith [(hw i g).2]
  have hsum := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset (Fin A))) => hcell g)
  have hrewrite :
      (∑ g : Fin A,
          ((flooredCopies Q y i g : ℝ) * w i g + 1)) =
        (∑ g : Fin A, (flooredCopies Q y i g : ℝ) * w i g) + A := by
    simp [Finset.sum_add_distrib]
  have hleft :
      (∑ g : Fin A, Q * y i g * w i g) = Q * crossValue w y i i := by
    simp [crossValue, Finset.mul_sum, mul_assoc]
  rw [hrewrite, hleft] at hsum
  linarith

/-- The manuscript's floor-and-complete construction gives an exact copied
allocation whose utility is within `A` of the scaled fractional target. -/
theorem hasReplicatedRounding_of_unitValues
    {A Q : ℕ} (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1) :
    HasReplicatedRounding A Q w := by
  intro y hy
  let D : Fin A → Fin A → ℕ := flooredCopies Q y
  let r : Fin A → ℕ := fun i => Q - ∑ g : Fin A, D i g
  let c : Fin A → ℕ := fun g => Q - ∑ i : Fin A, D i g
  have hr (i : Fin A) : ∑ g : Fin A, D i g ≤ Q :=
    flooredCopies_row_le (Q := Q) y hy i
  have hc (g : Fin A) : ∑ i : Fin A, D i g ≤ Q :=
    flooredCopies_column_le (Q := Q) y hy g
  have hr_total :
      (∑ i : Fin A, r i) + (∑ i : Fin A, ∑ g : Fin A, D i g) = A * Q := by
    calc
      (∑ i : Fin A, r i) + (∑ i : Fin A, ∑ g : Fin A, D i g) =
          ∑ i : Fin A, (r i + ∑ g : Fin A, D i g) :=
            Finset.sum_add_distrib.symm
      _ = ∑ _i : Fin A, Q := by
        apply Finset.sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (hr i)
      _ = A * Q := by simp
  have hc_total :
      (∑ g : Fin A, c g) + (∑ g : Fin A, ∑ i : Fin A, D i g) = A * Q := by
    calc
      (∑ g : Fin A, c g) + (∑ g : Fin A, ∑ i : Fin A, D i g) =
          ∑ g : Fin A, (c g + ∑ i : Fin A, D i g) :=
            Finset.sum_add_distrib.symm
      _ = ∑ _g : Fin A, Q := by
        apply Finset.sum_congr rfl
        intro g _
        exact Nat.sub_add_cancel (hc g)
      _ = A * Q := by simp
  have htotal : (∑ i : Fin A, r i) = ∑ g : Fin A, c g := by
    have hswap :
        (∑ i : Fin A, ∑ g : Fin A, D i g) =
          ∑ g : Fin A, ∑ i : Fin A, D i g := Finset.sum_comm
    omega
  obtain ⟨t, htr, htc⟩ := exists_natTransportation r c htotal
  let E : Fin A → Fin A → ℕ := fun i g => D i g + t i g
  have hrowE (i : Fin A) : ∑ g : Fin A, E i g = Q := by
    simp only [E, Finset.sum_add_distrib, htr i, r]
    have hle := hr i
    omega
  have hcolE (g : Fin A) : ∑ i : Fin A, E i g = Q := by
    simp only [E, Finset.sum_add_distrib, htc g, c]
    have hle := hc g
    omega
  obtain ⟨B, hB⟩ := exists_replicatedAssignment_of_counts E hcolE
  refine ⟨B, exactCopyQuota_of_counts E hrowE B hB, ?_⟩
  intro i
  have hfloor := flooredCopies_utility_loss (Q := Q) w y hw i
  have hle :
      (∑ g : Fin A, (D i g : ℝ) * w i g) ≤
        replicatedValue w B i i := by
    unfold replicatedValue
    apply Finset.sum_le_sum
    intro g _
    rw [hB i g]
    dsimp [E]
    simp only [Nat.cast_add]
    have ht : 0 ≤ (t i g : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg ht (hw i g).1]
  exact le_trans hfloor hle

end FairDivision.FE.Hardness
