import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignWithWeakBounds

/-!
# Real-to-rational rows for the balanced Pareto test

A real strict Pareto improvement gives a rational positive lower bound `q`
on its total gain. All remaining constraints are rational weak inequalities.
The finite Farkas transfer will return a rational point satisfying the
same bounds, before the positive margin is passed to the exact boxed search.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The Pareto LP rows, one nonnegativity row per allocation coordinate,
and one row retaining a strictly positive rational gain. -/
abbrev RationalParetoTransferRow (n m : ℕ) :=
  RationalParetoRow n m ⊕ ((Fin n × Fin m) ⊕ Unit)

/-- The transfer uses only the allocation coordinates; the boxed search's
positive margin is inserted after rational feasibility is obtained. -/
def rationalParetoTransferMatrix {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    RationalParetoTransferRow n m → (Fin n × Fin m) → ℚ
  | .inl row, k => rationalParetoMatrix v row (.inl k)
  | .inr (.inl h), k => if k = h then 1 else 0
  | .inr (.inr ()), k => v k.1 k.2

/-- The extra row forces total utility to exceed the candidate's total by
at least `q`, where `q>0` is chosen below a real improvement's gain. -/
def rationalParetoTransferRhs {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) (q : ℚ) :
    RationalParetoTransferRow n m → ℚ
  | .inl row => rationalParetoRhs v A row
  | .inr (.inl _) => 0
  | .inr (.inr ()) =>
      (∑ i : Fin n, rationalCandidateValue v A i) + q

end FairDivision.FE

namespace FairDivision.FE

private theorem rationalParetoTransfer_column_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (x : Fin n → Fin m → ℝ)
    (g : Fin m) (upper : Bool) :
    (∑ k : Fin n × Fin m,
      (rationalParetoTransferMatrix v (.inl (.inl (g, upper))) k : ℝ) *
        x k.1 k.2) =
      if upper then -(∑ i : Fin n, x i g) else ∑ i : Fin n, x i g := by
  cases upper <;>
    simp [rationalParetoTransferMatrix, rationalParetoMatrix,
      Fintype.sum_prod_type, apply_ite, ite_mul, Finset.sum_ite_eq',
      Finset.sum_neg_distrib]

private theorem rationalParetoTransfer_row_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (x : Fin n → Fin m → ℝ)
    (i : Fin n) (upper : Bool) :
    (∑ k : Fin n × Fin m,
      (rationalParetoTransferMatrix v (.inl (.inr (.inl (i, upper)))) k : ℝ) *
        x k.1 k.2) =
      if upper then -(∑ g : Fin m, x i g) else ∑ g : Fin m, x i g := by
  cases upper <;>
    simp [rationalParetoTransferMatrix, rationalParetoMatrix,
      Fintype.sum_prod_type, apply_ite, ite_mul, Finset.sum_ite_eq',
      Finset.sum_neg_distrib]

private theorem rationalParetoTransfer_utility_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (x : Fin n → Fin m → ℝ)
    (i : Fin n) :
    (∑ k : Fin n × Fin m,
      (rationalParetoTransferMatrix v (.inl (.inr (.inr (.inl i)))) k : ℝ) *
        x k.1 k.2) =
      fractionalValue (fun i g => (v i g : ℝ)) x i := by
  simp [rationalParetoTransferMatrix, rationalParetoMatrix,
    fractionalValue, Fintype.sum_prod_type, apply_ite, ite_mul,
    Finset.sum_ite_eq', mul_comm]

private theorem rationalParetoTransfer_total_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (x : Fin n → Fin m → ℝ) :
    (∑ k : Fin n × Fin m,
      (rationalParetoTransferMatrix v
        (.inl (.inr (.inr (.inr ())))) k : ℝ) * x k.1 k.2) =
      ∑ i : Fin n, fractionalValue (fun i g => (v i g : ℝ)) x i := by
  simp [rationalParetoTransferMatrix, rationalParetoMatrix,
    fractionalValue, Fintype.sum_prod_type, mul_comm]

/-- All rational weak transfer rows hold at a real balanced Pareto-test
point whose total gain exceeds the chosen rational `q`. -/
theorem rationalParetoTransfer_real_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (q : ℚ) (hq : 0 ≤ q)
    (x : Fin n → Fin m → ℝ)
    (hx : ParetoTestFeasible (fun i g => (v i g : ℝ)) A x)
    (hgain :
      (∑ i : Fin n, additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) +
        (q : ℝ) ≤
      ∑ i : Fin n, fractionalValue (fun i g => (v i g : ℝ)) x i) :
    ∀ row : RationalParetoTransferRow n m,
      (rationalParetoTransferRhs v A q row : ℝ) ≤
        ∑ k : Fin n × Fin m,
          (rationalParetoTransferMatrix v row k : ℝ) * x k.1 k.2 := by
  classical
  intro row
  rcases row with row | h
  · rcases row with ⟨g, upper⟩ | ⟨i, upper⟩ | i | u
    · rw [rationalParetoTransfer_column_sum]
      cases upper
      · simpa [rationalParetoTransferRhs, rationalParetoRhs] using
          le_of_eq (hx.1.2.1 g).symm
      · simpa [rationalParetoTransferRhs, rationalParetoRhs] using
          le_of_eq (congrArg Neg.neg (hx.1.2.1 g)).symm
    · rw [rationalParetoTransfer_row_sum]
      cases upper
      · simpa [rationalParetoTransferRhs, rationalParetoRhs] using
          (hx.1.2.2 i).1
      · simpa [rationalParetoTransferRhs, rationalParetoRhs] using
          (neg_le_neg_iff.mpr (hx.1.2.2 i).2)
    · rw [rationalParetoTransfer_utility_sum]
      simpa [rationalParetoTransferRhs, rationalParetoRhs,
        rationalCandidateValue, additiveValue] using hx.2 i
    · cases u
      rw [rationalParetoTransfer_total_sum]
      have hcand :
          ((∑ i : Fin n, rationalCandidateValue v A i : ℚ) : ℝ) =
            ∑ i : Fin n,
              additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) := by
        simp [rationalCandidateValue, additiveValue]
      have hbase := le_trans
        (le_add_of_nonneg_right (show (0 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq))
        hgain
      simpa [rationalParetoTransferRhs, rationalParetoRhs, hcand] using hbase
  · rcases h with h | u
    · simpa [rationalParetoTransferMatrix, rationalParetoTransferRhs,
        apply_ite, ite_mul, Fintype.sum_ite_eq'] using hx.1.1 h.1 h.2
    · cases u
      have hcand :
          ((∑ i : Fin n, rationalCandidateValue v A i : ℚ) : ℝ) =
            ∑ i : Fin n,
              additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) := by
        simp [rationalCandidateValue, additiveValue]
      convert hgain using 1
      · simp [rationalParetoTransferRhs, hcand]
      · simp [rationalParetoTransferMatrix, fractionalValue,
          Fintype.sum_prod_type, mul_comm]


end FairDivision.FE
