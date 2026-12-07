import FairDivision.Markets.Matching.DivisibleExactSlotProjection
import FairDivision.Computation.Optimization.Flow.IntegralOptimum

/-!
# Equal-mass and balanced fractional feasibility at exact divisibility

When `n∣m`, complete assignment and the lower balanced row bounds force
every row to have exactly `m/n` mass. Thus the balanced and equal-mass
fractional feasible sets coincide.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact equal mass implies balanced fractional feasibility. -/
theorem equalMass_balancedFractional_of_divisible {n m : ℕ}
    (hdiv : n ∣ m) (x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x) : IsBalancedFractional x := by
  refine ⟨hx.1, hx.2.1, ?_⟩
  intro i
  rw [hx.2.2 i, ← Nat.cast_div_charZero hdiv]
  constructor <;> linarith

/-- Under exact divisibility, balanced fractional feasibility implies
exact equal-mass feasibility. -/
theorem balancedFractional_equalMass_of_divisible {n m : ℕ}
    (hdiv : n ∣ m) (x : Fin n → Fin m → ℝ)
    (hx : IsBalancedFractional x) : IsEqualMassFractional x := by
  have hlo (i : Fin n) :
      ((m / n : ℕ) : ℝ) ≤ ∑ g : Fin m, x i g := (hx.2.2 i).1
  have htotal :
      (∑ i : Fin n, ∑ g : Fin m, x i g) = (m : ℝ) := by
    rw [Finset.sum_comm]
    simp [hx.2.1]
  have hm : m = n * (m / n) := (Nat.mul_div_cancel' hdiv).symm
  have hconst :
      (∑ i : Fin n, ((m / n : ℕ) : ℝ)) = (m : ℝ) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact_mod_cast hm.symm
  have hhi (i : Fin n) :
      (∑ g : Fin m, x i g) ≤ ((m / n : ℕ) : ℝ) := by
    by_contra h
    have hstrict : ((m / n : ℕ) : ℝ) < ∑ g : Fin m, x i g :=
      lt_of_not_ge h
    have hsumlt :
        (∑ j : Fin n, ((m / n : ℕ) : ℝ)) <
          ∑ j : Fin n, ∑ g : Fin m, x j g := by
      apply Finset.sum_lt_sum
      · intro j _
        exact hlo j
      · exact ⟨i, Finset.mem_univ _, hstrict⟩
    rw [hconst, htotal] at hsumlt
    exact (lt_irrefl _) hsumlt
  refine ⟨hx.1, hx.2.1, ?_⟩
  intro i
  have heq : (∑ g : Fin m, x i g) = ((m / n : ℕ) : ℝ) :=
    le_antisymm (hhi i) (hlo i)
  rw [heq, Nat.cast_div_charZero hdiv]

/-- The paper's upper quota equals the lower quota in the divisible case;
the complete-column equations already force this equality in the code's
floor/floor-plus-one representation. -/
theorem balancedFractional_iff_paper_quotas {n m : ℕ}
    (x : Fin n → Fin m → ℝ) :
    IsBalancedFractional x ↔
      (∀ i g, 0 ≤ x i g) ∧
      (∀ g, ∑ i : Fin n, x i g = 1) ∧
      (∀ i, ((m / n : ℕ) : ℝ) ≤ ∑ g : Fin m, x i g ∧
        (∑ g : Fin m, x i g) ≤
          ((m / n + if n ∣ m then 0 else 1 : ℕ) : ℝ)) := by
  constructor
  · intro hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    intro i
    refine ⟨(hx.2.2 i).1, ?_⟩
    by_cases hdiv : n ∣ m
    · have hrow := (balancedFractional_equalMass_of_divisible hdiv x hx).2.2 i
      rw [← Nat.cast_div_charZero hdiv] at hrow
      simpa [hdiv] using le_of_eq hrow
    · simpa [hdiv] using (hx.2.2 i).2
  · intro hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    intro i
    refine ⟨(hx.2.2 i).1, ?_⟩
    have hupper := (hx.2.2 i).2
    by_cases hdiv : n ∣ m
    · simp only [if_pos hdiv, Nat.add_zero] at hupper
      exact hupper.trans (by linarith)
    · simpa [hdiv] using hupper

/-- L22: arbitrary real linear coefficients, rather than a restriction to
one valuation table or strictly positive welfare weights. -/
theorem exists_balanced_integral_linear_max {n m : ℕ} (hn : 0 < n)
    (c : Fin n → Fin m → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧
      ∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
        (∑ i : Fin n, ∑ g : Fin m, x i g * c i g) ≤
          ∑ i : Fin n, ∑ g : Fin m, integralFractional A i g * c i g := by
  simpa only [Optimization.weightedWelfare, fractionalValue, one_mul] using
    Optimization.exists_weighted_integral_max hn c (fun _ => 1)

/-- L22 for the exactly balanced polytope: a complete integral allocation
attains every real linear objective on the exact-quota feasible set. -/
theorem exists_exact_mass_integral_linear_max {n m : ℕ}
    (hn : 0 < n) (hdiv : n ∣ m) (c : Fin n → Fin m → ℝ) :
    ∃ A : Allocation n m, IsEqualMassFractional (integralFractional A) ∧
      ∀ x : Fin n → Fin m → ℝ, IsEqualMassFractional x →
        (∑ i : Fin n, ∑ g : Fin m, x i g * c i g) ≤
          ∑ i : Fin n, ∑ g : Fin m, integralFractional A i g * c i g := by
  obtain ⟨A, hA, hmax⟩ := exists_balanced_integral_linear_max hn c
  refine ⟨A, balancedFractional_equalMass_of_divisible hdiv _
    (balanced_integral_fractional A hA), ?_⟩
  intro x hx
  exact hmax x (equalMass_balancedFractional_of_divisible hdiv x hx)

end FairDivision.FE
