import FairDivision.Computation.Optimization.Convexity.WeightedDeterminantDegree
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationMatrix

/-! A shifted comparison minor has total degree at most one in each agent's items. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.ShiftedComparisonDegree
open FairDivision.Optimization WeightedDeterminantDegree

def rowWeight {n m : ℕ} (i : Fin n) : ((Fin n × Fin m) →₀ ℕ) →+ ℕ where
  toFun e := ∑ g : Fin m, e (i,g)
  map_zero' := by simp
  map_add' e f := by simp [Finset.sum_add_distrib]

noncomputable def shifted {n m : ℕ} (v : Fin n → Fin m → ℤ) (i : Fin n) (g : Fin m) :
    MvPolynomial (Fin n × Fin m) ℤ := MvPolynomial.C (v i g) + MvPolynomial.X (i,g)

private theorem single_weight {n m : ℕ} (i a : Fin n) (g : Fin m) :
    rowWeight i (Finsupp.single (a,g) 1) = if a = i then 1 else 0 := by
  by_cases h : a = i
  · subst a; simp [rowWeight,Finsupp.single_apply,Prod.mk.injEq,eq_comm]
  · simp [rowWeight,Finsupp.single_apply,Prod.mk.injEq,h,Ne.symm h]

private theorem entry_bound {n m : ℕ} (v : Fin n → Fin m → ℤ) (anchor i : Fin n)
    (r : ComparisonEquationRow n m) (c : ComparisonEquationColumn n anchor) :
    Bounded (rowWeight i) (if c = Sum.inl i then 1 else 0) (comparisonEquationMatrix (shifted v) anchor r c) := by
  have var (a : Fin n) (g : Fin m) : Bounded (rowWeight i) (if a=i then 1 else 0) (shifted v a g) := by
    apply WeightedDeterminantDegree.add (constant _ _ _)
    simpa only [single_weight] using WeightedDeterminantDegree.variable (R := ℤ) (rowWeight i) (a,g)
  have z (d : ℕ) : Bounded (rowWeight (m := m) i) d (0 : MvPolynomial _ ℤ) := by simpa using constant (rowWeight (m := m) i) d (0 : ℤ)
  have o (d : ℕ) : Bounded (rowWeight (m := m) i) d (1 : MvPolynomial _ ℤ) := by simpa using constant (rowWeight (m := m) i) d (1 : ℤ)
  cases c with
  | inl a =>
    simp only [comparisonEquationMatrix,Sum.inl.injEq]
    apply WeightedDeterminantDegree.sub
    · by_cases h : a = r.2.1.1
      · subst a; simpa using var r.2.1.1 r.1
      · simpa only [if_neg h] using z (if a=i then 1 else 0)
    · by_cases h : a = r.2.1.2
      · subst a; simpa using var r.2.1.2 r.1
      · simpa only [if_neg h] using z (if a=i then 1 else 0)
  | inr a =>
    simp only [comparisonEquationMatrix,reduceCtorEq,ite_false]
    apply WeightedDeterminantDegree.sub <;> split <;> first | exact o _ | exact z _

theorem minor_row_degree {n m k : ℕ} (v : Fin n → Fin m → ℤ) (anchor : Fin n)
    (rows : Fin k → ComparisonEquationRow n m) (cols : Fin k → ComparisonEquationColumn n anchor)
    (hcols : Function.Injective cols) (e : (Fin n × Fin m) →₀ ℕ)
    (he : e ∈ ((comparisonEquationMatrix (shifted v) anchor).submatrix rows cols).det.support) :
    ∀ i, ∑ g : Fin m, e (i,g) ≤ 1 := by
  intro i
  let A := (comparisonEquationMatrix (shifted v) anchor).submatrix rows cols
  let d (j : Fin k) : ℕ := if cols j = Sum.inl i then 1 else 0
  have hd := determinant (rowWeight i) A d (fun u j => entry_bound v anchor i (rows u) (cols j)) e he
  apply hd.trans
  by_cases hc : ∃ j, cols j = Sum.inl i
  · obtain ⟨j,hj⟩ := hc
    rw [Finset.sum_eq_single j]
    · simp [d,hj]
    · intro b _ hbj
      exact if_neg (fun hb => hbj (hcols (hb.trans hj.symm)))
    · simp
  · push Not at hc
    simp [d,hc]

end FairDivision.FE.MixedManna.ShiftedComparisonDegree
