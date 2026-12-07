import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Existence

/-!
# The Pareto test used by the fixed-agent algorithm

Section 5 tests fractional efficiency by maximizing total utility over the
balanced fractional allocations that weakly improve every agent. The logical
criterion below isolates why a strict improvement is equivalent to a strict
increase in the objective. It does not assert the complexity of solving the LP.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The feasible region of the manuscript's Pareto-improvement LP. -/
def ParetoTestFeasible {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (x : Fin n → Fin m → ℝ) : Prop :=
  IsBalancedFractional x ∧
    ∀ i : Fin n, additiveValue v i (bundle A i) ≤ fractionalValue v x i

/-- A feasible Pareto test point has strict total gain exactly when some agent
has strict individual gain. -/
theorem paretoTest_strict_total_iff_strict_agent {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (A : Allocation n m)
    (x : Fin n → Fin m → ℝ) (hx : ParetoTestFeasible v A x) :
    (∑ i : Fin n, additiveValue v i (bundle A i)) <
      (∑ i : Fin n, fractionalValue v x i) ↔
    ∃ i : Fin n, additiveValue v i (bundle A i) < fractionalValue v x i := by
  constructor
  · intro h
    by_contra hnone
    have hall : ∀ i : Fin n,
        fractionalValue v x i ≤ additiveValue v i (bundle A i) := by
      intro i
      exact le_of_not_gt (by simpa using (not_exists.mp hnone i))
    exact (not_lt_of_ge (Finset.sum_le_sum (fun i _ => hall i))) h
  · rintro ⟨i, hi⟩
    exact Finset.sum_lt_sum (fun j _ => hx.2 j) ⟨i, Finset.mem_univ _, hi⟩

/-- A balanced integral allocation is constrained fPO precisely when no
feasible point of the Pareto test has larger objective. -/
theorem constrainedFPO_iff_paretoTest_no_strict_total {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (A : Allocation n m) :
    IsConstrainedFPO v A ↔
      ∀ x : Fin n → Fin m → ℝ, ParetoTestFeasible v A x →
        (∑ i : Fin n, fractionalValue v x i) ≤
          (∑ i : Fin n, additiveValue v i (bundle A i)) := by
  constructor
  · intro hfpo x hx
    exact le_of_not_gt (by
      intro hstrict
      exact hfpo x hx.1 ⟨hx.2,
        (paretoTest_strict_total_iff_strict_agent v A x hx).mp hstrict⟩)
  · intro hno x hbal ⟨hweak, i, hstrict⟩
    have hx : ParetoTestFeasible v A x := ⟨hbal, hweak⟩
    exact not_lt_of_ge (hno x hx)
      ((paretoTest_strict_total_iff_strict_agent v A x hx).mpr ⟨i, hstrict⟩)

end FairDivision.FE
