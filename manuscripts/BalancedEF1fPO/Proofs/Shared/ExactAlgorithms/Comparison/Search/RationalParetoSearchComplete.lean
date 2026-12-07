import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoTransferComplete

/-!
# Completeness of the exact balanced Pareto-improvement test

The weak rational transfer produces an allocation whose total utility gain
exceeds a rational `q` in `(0,1]`. Inserting `q` as the boxed LP's positive
margin coordinate turns that allocation into a point accepted by the exact
finite search.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Add the transferred positive gain as the LP margin coordinate. -/
def rationalParetoWithMargin {n m : ℕ}
    (y : Fin n × Fin m → ℚ) (q : ℚ) :
    RationalParetoColumn n m → ℚ
  | .inl k => y k
  | .inr () => q

/-- The rational transfer rows supply all boxed Pareto-program constraints. -/
theorem rationalParetoWithMargin_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (q : ℚ) (hqpos : 0 < q) (hqone : q ≤ 1)
    (y : Fin n × Fin m → ℚ)
    (hy : ∀ row : RationalParetoTransferRow n m,
      rationalParetoTransferRhs v A q row ≤
        ∑ k : Fin n × Fin m,
          rationalParetoTransferMatrix v row k * y k) :
    (∀ row : RationalParetoRow n m,
      rationalParetoRhs v A row ≤
        ∑ col : RationalParetoColumn n m,
          rationalParetoMatrix v row col *
            rationalParetoWithMargin y q col) ∧
    (∀ col : RationalParetoColumn n m,
      rationalParetoLower col ≤ rationalParetoWithMargin y q col ∧
        rationalParetoWithMargin y q col ≤ rationalParetoUpper col) ∧
    0 < rationalParetoWithMargin y q (.inr ()) := by
  classical
  have hnonneg (i : Fin n) (g : Fin m) : 0 ≤ y (i, g) := by
    have h := hy (.inr (.inl (i, g)))
    simpa [rationalParetoTransferRhs, rationalParetoTransferMatrix,
      apply_ite, ite_mul, Fintype.sum_ite_eq'] using h
  have hcolumn (g : Fin m) : ∑ i : Fin n, y (i, g) = 1 := by
    have hlo := hy (.inl (.inl (g, false)))
    have hhi := hy (.inl (.inl (g, true)))
    simp [rationalParetoTransferRhs, rationalParetoRhs,
      rationalParetoTransferMatrix, rationalParetoMatrix,
      Fintype.sum_prod_type, Finset.sum_comm, ite_mul,
      Finset.sum_neg_distrib] at hlo hhi
    linarith
  have hupper (i : Fin n) (g : Fin m) : y (i, g) ≤ 1 := by
    have hsingle : y (i, g) ≤ ∑ j : Fin n, y (j, g) :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin n => y (j, g))
        (fun j _ => hnonneg j g) (Finset.mem_univ i)
    rw [hcolumn g] at hsingle
    exact hsingle
  refine ⟨?_, ?_, ?_⟩
  · intro row
    rcases row with ⟨g, upper⟩ | ⟨i, upper⟩ | i | ⟨⟩
    · have h := hy (.inl (.inl (g, upper)))
      simpa [rationalParetoRhs, rationalParetoTransferRhs,
        rationalParetoMatrix, rationalParetoTransferMatrix,
        rationalParetoWithMargin, Fintype.sum_sum_type] using h
    · have h := hy (.inl (.inr (.inl (i, upper))))
      simpa [rationalParetoRhs, rationalParetoTransferRhs,
        rationalParetoMatrix, rationalParetoTransferMatrix,
        rationalParetoWithMargin, Fintype.sum_sum_type] using h
    · have h := hy (.inl (.inr (.inr (.inl i))))
      simpa [rationalParetoRhs, rationalParetoTransferRhs,
        rationalParetoMatrix, rationalParetoTransferMatrix,
        rationalParetoWithMargin, Fintype.sum_sum_type] using h
    · have h := hy (.inr (.inr ()))
      simp [rationalParetoRhs, rationalParetoTransferRhs,
        rationalParetoMatrix, rationalParetoTransferMatrix,
        rationalParetoWithMargin, Fintype.sum_sum_type] at h ⊢
      linarith
  · intro col
    cases col with
    | inl k =>
        exact ⟨hnonneg k.1 k.2, hupper k.1 k.2⟩
    | inr u =>
        cases u
        exact ⟨hqpos.le, hqone⟩
  · exact hqpos

/-- A real balanced Pareto improvement makes the exact rational boxed LP
search return a concrete strictly improving rational point. -/
theorem exists_rationalParetoImprovementSearch_of_real {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (x : Fin n → Fin m → ℝ)
    (hx : ParetoTestFeasible (fun i g => (v i g : ℝ)) A x)
    (hstrict :
      (∑ i : Fin n,
        additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) <
      ∑ i : Fin n,
        fractionalValue (fun i g => (v i g : ℝ)) x i) :
    ∃ z : RationalParetoColumn n m → ℚ,
      rationalParetoImprovementSearch v A = some z := by
  obtain ⟨q, y, hqpos, hqone, hy⟩ :=
    exists_rationalParetoTransfer_of_real_improvement v A x hx hstrict
  let z := rationalParetoWithMargin y q
  obtain ⟨hrows, hbox, hpos⟩ :=
    rationalParetoWithMargin_feasible v A q hqpos hqone y hy
  letI : LinearOrder (RationalParetoRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (RationalParetoColumn n m) := finiteEncodingLinearOrder _
  obtain ⟨w, hw, _, _, _⟩ :=
    boxedFinitePositiveMarginSearch_complete
      (rationalParetoMatrix v) (rationalParetoRhs v A)
      rationalParetoLower rationalParetoUpper (.inr ()) rfl
      z hrows hbox hpos
  exact ⟨w, hw⟩

/-- The exact Pareto test is complete: every failure of constrained fPO
causes it to return a rational strict improvement. -/
theorem rationalParetoImprovementSearch_complete_of_not_fPO {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (hnot : ¬ IsConstrainedFPO (fun i g => (v i g : ℝ)) A) :
    ∃ z : RationalParetoColumn n m → ℚ,
      rationalParetoImprovementSearch v A = some z := by
  have hnototal :=
    (constrainedFPO_iff_paretoTest_no_strict_total
      (fun i g => (v i g : ℝ)) A).not.mp hnot
  push_neg at hnototal
  obtain ⟨x, hx, hstrict⟩ := hnototal
  exact exists_rationalParetoImprovementSearch_of_real v A x hx hstrict

end FairDivision.FE
