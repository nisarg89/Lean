import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoTest
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedFiniteMarginSearch
import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteEncodingOrder

/-!
# Exact rational Pareto-improvement program

The balanced fractional Pareto test in FE Section 5 has a weak row for each
item total, agent quota, and agent utility, plus one row saying that total
utility exceeds the candidate's total by a positive margin. The margin is
bounded by one; every strict gain admits a smaller margin in `(0,1]`.
The program uses the existing exact boxed rational basis scanner. Its
computational cost is not yet certified polynomial in the input length.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Item equations, agent quota inequalities, individual utility floors,
and the positive total-gain condition. `false` denotes the lower row. -/
abbrev RationalParetoRow (n m : ℕ) :=
  (Fin m × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin n ⊕ Unit))

/-- One fractional item coordinate and one common strict-gain margin. -/
abbrev RationalParetoColumn (n m : ℕ) :=
  (Fin n × Fin m) ⊕ Unit

/-- The candidate's exact rational utility for one agent. -/
def rationalCandidateValue {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) (i : Fin n) : ℚ :=
  ∑ g ∈ bundle A i, v i g

/-- Coefficients of the rational balanced Pareto-improvement program. -/
def rationalParetoMatrix {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    RationalParetoRow n m → RationalParetoColumn n m → ℚ
  | .inl (g, upper), .inl (_, h) =>
      if h = g then (if upper then -1 else 1) else 0
  | .inr (.inl (i, upper)), .inl (j, _) =>
      if j = i then (if upper then -1 else 1) else 0
  | .inr (.inr (.inl i)), .inl (j, g) =>
      if j = i then v i g else 0
  | .inr (.inr (.inr ())), .inl (j, g) => v j g
  | .inr (.inr (.inr ())), .inr () => -1
  | _, .inr () => 0

/-- Lower bounds for the weak inequalities in the Pareto test. -/
def rationalParetoRhs {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    RationalParetoRow n m → ℚ
  | .inl (_, upper) => if upper then -1 else 1
  | .inr (.inl (_, upper)) =>
      if upper then -(((m / n : ℕ) : ℚ) + 1) else ((m / n : ℕ) : ℚ)
  | .inr (.inr (.inl i)) => rationalCandidateValue v A i
  | .inr (.inr (.inr ())) =>
      ∑ i : Fin n, rationalCandidateValue v A i

/-- The exact search boxes every fractional coordinate and the gain margin
between zero and one. -/
def rationalParetoLower {n m : ℕ} : RationalParetoColumn n m → ℚ :=
  fun _ => 0

def rationalParetoUpper {n m : ℕ} : RationalParetoColumn n m → ℚ :=
  fun _ => 1

/-- Return a rational balanced fractional Pareto improvement, if one exists.
The returned function also has a positive gain-margin coordinate. -/
def rationalParetoImprovementSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    Option (RationalParetoColumn n m → ℚ) := by
  letI : LinearOrder (RationalParetoRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (RationalParetoColumn n m) := finiteEncodingLinearOrder _
  exact boxedFinitePositiveMarginSearch
    (rationalParetoMatrix v) (rationalParetoRhs v A)
    rationalParetoLower rationalParetoUpper (.inr ())

/-- Every returned point satisfies all exact rational LP rows, its box,
and a strictly positive gain margin. -/
theorem rationalParetoImprovementSearch_rows {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (z : RationalParetoColumn n m → ℚ)
    (hz : rationalParetoImprovementSearch v A = some z) :
    (∀ row : RationalParetoRow n m,
      rationalParetoRhs v A row ≤
        ∑ col : RationalParetoColumn n m,
          rationalParetoMatrix v row col * z col) ∧
    (∀ col : RationalParetoColumn n m,
      0 ≤ z col ∧ z col ≤ 1) ∧
    0 < z (.inr ()) := by
  letI : LinearOrder (RationalParetoRow n m) := finiteEncodingLinearOrder _
  letI : LinearOrder (RationalParetoColumn n m) := finiteEncodingLinearOrder _
  exact boxedFinitePositiveMarginSearch_sound
    (rationalParetoMatrix v) (rationalParetoRhs v A)
    rationalParetoLower rationalParetoUpper (.inr ()) rfl z hz


/-- Decode the two item-total rows of the Pareto program. -/
private theorem rationalPareto_column_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (z : RationalParetoColumn n m → ℚ) (g : Fin m) :
    (∑ col : RationalParetoColumn n m,
      rationalParetoMatrix v (.inl (g, false)) col * z col) =
        ∑ i : Fin n, z (.inl (i, g)) := by
  simp [rationalParetoMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, Finset.sum_comm]

private theorem rationalPareto_column_neg_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (z : RationalParetoColumn n m → ℚ) (g : Fin m) :
    (∑ col : RationalParetoColumn n m,
      rationalParetoMatrix v (.inl (g, true)) col * z col) =
        -(∑ i : Fin n, z (.inl (i, g))) := by
  simp [rationalParetoMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, Finset.sum_comm,
    Finset.sum_neg_distrib]

/-- Decode the two agent-quota rows of the Pareto program. -/
private theorem rationalPareto_row_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (z : RationalParetoColumn n m → ℚ) (i : Fin n) :
    (∑ col : RationalParetoColumn n m,
      rationalParetoMatrix v (.inr (.inl (i, false))) col * z col) =
        ∑ g : Fin m, z (.inl (i, g)) := by
  simp [rationalParetoMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, Finset.sum_comm]

private theorem rationalPareto_row_neg_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (z : RationalParetoColumn n m → ℚ) (i : Fin n) :
    (∑ col : RationalParetoColumn n m,
      rationalParetoMatrix v (.inr (.inl (i, true))) col * z col) =
        -(∑ g : Fin m, z (.inl (i, g))) := by
  simp [rationalParetoMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, Finset.sum_comm,
    Finset.sum_neg_distrib]

/-- Decode one individual utility-floor row. -/
private theorem rationalPareto_gain_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (z : RationalParetoColumn n m → ℚ) (i : Fin n) :
    (∑ col : RationalParetoColumn n m,
      rationalParetoMatrix v (.inr (.inr (.inl i))) col * z col) =
        ∑ g : Fin m, z (.inl (i, g)) * v i g := by
  simp [rationalParetoMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, Finset.sum_comm, mul_comm]

/-- Decode the positive total-gain margin row. -/
private theorem rationalPareto_total_sum {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (z : RationalParetoColumn n m → ℚ) :
    (∑ col : RationalParetoColumn n m,
      rationalParetoMatrix v (.inr (.inr (.inr ()))) col * z col) =
        (∑ i : Fin n, ∑ g : Fin m,
          z (.inl (i, g)) * v i g) - z (.inr ()) := by
  simp [rationalParetoMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, mul_comm, sub_eq_add_neg]



/-- A successful exact LP search satisfies the manuscript's rational
balancedness, individual nonloss, and strict total-gain conditions. -/
theorem rationalParetoImprovementSearch_rational_sound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (z : RationalParetoColumn n m → ℚ)
    (hz : rationalParetoImprovementSearch v A = some z) :
    (∀ i g, 0 ≤ z (.inl (i, g))) ∧
    (∀ g, ∑ i : Fin n, z (.inl (i, g)) = 1) ∧
    (∀ i : Fin n,
      ((m / n : ℕ) : ℚ) ≤ ∑ g : Fin m, z (.inl (i, g)) ∧
      (∑ g : Fin m, z (.inl (i, g))) ≤ ((m / n : ℕ) : ℚ) + 1) ∧
    (∀ i : Fin n,
      rationalCandidateValue v A i ≤
        ∑ g : Fin m, z (.inl (i, g)) * v i g) ∧
    (∑ i : Fin n, rationalCandidateValue v A i) <
      ∑ i : Fin n, ∑ g : Fin m, z (.inl (i, g)) * v i g := by
  obtain ⟨hrows, hbox, hmargin⟩ :=
    rationalParetoImprovementSearch_rows v A z hz
  refine ⟨(fun i g => (hbox (.inl (i, g))).1), ?_, ?_, ?_, ?_⟩
  · intro g
    have hlo := hrows (.inl (g, false))
    have hhi := hrows (.inl (g, true))
    rw [rationalPareto_column_sum] at hlo
    rw [rationalPareto_column_neg_sum] at hhi
    simp [rationalParetoRhs] at hlo hhi
    linarith
  · intro i
    have hlo := hrows (.inr (.inl (i, false)))
    have hhi := hrows (.inr (.inl (i, true)))
    rw [rationalPareto_row_sum] at hlo
    rw [rationalPareto_row_neg_sum] at hhi
    simp [rationalParetoRhs] at hlo hhi
    constructor <;> linarith
  · intro i
    have h := hrows (.inr (.inr (.inl i)))
    rw [rationalPareto_gain_sum] at h
    exact h
  · have h := hrows (.inr (.inr (.inr ())))
    rw [rationalPareto_total_sum] at h
    have hpos := hmargin
    dsimp [rationalParetoRhs] at h
    linarith

/-- Every successful exact test witnesses failure of constrained fPO for
the integral candidate, with the real competitor required by the paper. -/
theorem rationalParetoImprovementSearch_sound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (z : RationalParetoColumn n m → ℚ)
    (hz : rationalParetoImprovementSearch v A = some z) :
    ¬ IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  obtain ⟨hnonneg, hcolumn, hrow, hgain, hstrict⟩ :=
    rationalParetoImprovementSearch_rational_sound v A z hz
  let x : Fin n → Fin m → ℝ :=
    fun i g => (z (.inl (i, g)) : ℝ)
  have hbal : IsBalancedFractional x := by
    refine ⟨?_, ?_, ?_⟩
    · intro i g
      change (0 : ℝ) ≤ (z (.inl (i, g)) : ℝ)
      exact_mod_cast hnonneg i g
    · intro g
      change (∑ i : Fin n, (z (.inl (i, g)) : ℝ)) = 1
      exact_mod_cast hcolumn g
    · intro i
      obtain ⟨hlo, hhi⟩ := hrow i
      constructor
      · change ((m / n : ℕ) : ℝ) ≤
          ∑ g : Fin m, (z (.inl (i, g)) : ℝ)
        exact_mod_cast hlo
      · change (∑ g : Fin m, (z (.inl (i, g)) : ℝ)) ≤
          ((m / n : ℕ) : ℝ) + 1
        exact_mod_cast hhi
  have hweak : ∀ i : Fin n,
      additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) ≤
        fractionalValue (fun i g => (v i g : ℝ)) x i := by
    intro i
    have hcast : (rationalCandidateValue v A i : ℝ) ≤
        ((∑ g : Fin m, z (.inl (i, g)) * v i g : ℚ) : ℝ) := by
      exact_mod_cast (hgain i)
    simpa [rationalCandidateValue, additiveValue, fractionalValue, x] using hcast
  have htotal :
      (∑ i : Fin n,
        additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) <
      ∑ i : Fin n,
        fractionalValue (fun i g => (v i g : ℝ)) x i := by
    have hcast :
        ((∑ i : Fin n, rationalCandidateValue v A i : ℚ) : ℝ) <
        ((∑ i : Fin n, ∑ g : Fin m,
          z (.inl (i, g)) * v i g : ℚ) : ℝ) := by
      exact_mod_cast hstrict
    simpa [rationalCandidateValue, additiveValue, fractionalValue, x] using hcast
  intro hfpo
  have hx : ParetoTestFeasible (fun i g => (v i g : ℝ)) A x :=
    ⟨hbal, hweak⟩
  have hno := (constrainedFPO_iff_paretoTest_no_strict_total
    (fun i g => (v i g : ℝ)) A).mp hfpo x hx
  exact not_lt_of_ge hno htotal


end FairDivision.FE
