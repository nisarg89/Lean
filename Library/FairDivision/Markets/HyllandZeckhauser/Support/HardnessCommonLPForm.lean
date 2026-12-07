import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSubmatchingCompletion
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonGain
import ArithmeticPrograms.LinearProgramming.FiniteLP

/-!
# Finite LP for maximum common improvement

The primal minimizes `t⁻-t⁺` over a nonnegative submatching `y` subject to
`w_i(y_i)-w_i(x_i) ≥ t⁺-t⁻` for every agent. Splitting the free common-gain
variable into two nonnegative columns forces the eventual dual welfare
weights to sum exactly to one. Row and column *upper* bounds give nonnegative
row potentials and prices. A submatching completion proves that this primal
has the same optimum as the paper's doubly stochastic formulation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

abbrev CommonLPRow (A : ℕ) := (Fin A ⊕ Fin A) ⊕ Fin A
abbrev CommonLPVar (A : ℕ) := (Fin A × Fin A) ⊕ Bool

/-- `true` is the positive part of the free gain variable; `false` is
its negative part. -/
def commonLPMatrix {A : ℕ} (z : CommonLPVar A → ℝ)
    (i g : Fin A) : ℝ := z (.inl (i, g))

def commonLPGain {A : ℕ} (z : CommonLPVar A → ℝ) : ℝ :=
  z (.inr true) - z (.inr false)

/-- Coefficients in the `A z ≥ b` standard form. -/
def commonLP_A {A : ℕ} (w : Fin A → Fin A → ℝ) :
    CommonLPRow A → CommonLPVar A → ℝ
  | .inl (.inl i), .inl (j, _) => if i = j then -1 else 0
  | .inl (.inr g), .inl (_, h) => if g = h then -1 else 0
  | .inr i, .inl (j, g) => if i = j then w i g else 0
  | .inr _, .inr true => -1
  | .inr _, .inr false => 1
  | .inl _, .inr _ => 0

/-- Right-hand side: row and column upper bounds, and baseline utilities. -/
def commonLP_b {A : ℕ} (w x : Fin A → Fin A → ℝ) :
    CommonLPRow A → ℝ
  | .inl _ => -1
  | .inr i => crossValue w x i i

/-- Minimize the negative common gain. -/
def commonLP_c {A : ℕ} : CommonLPVar A → ℝ
  | .inl _ => 0
  | .inr true => -1
  | .inr false => 1


/-- The row-bound equation in the finite standard-form primal. -/
theorem commonLP_row_eq {A : ℕ} (w : Fin A → Fin A → ℝ)
    (z : CommonLPVar A → ℝ) (i : Fin A) :
    (∑ j : CommonLPVar A, commonLP_A w (.inl (.inl i)) j * z j) =
      -∑ g : Fin A, commonLPMatrix z i g := by
  simp only [commonLP_A, commonLPMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, ite_mul, neg_one_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq', Finset.sum_neg_distrib]

/-- The column-bound equation in the finite standard-form primal. -/
theorem commonLP_column_eq {A : ℕ} (w : Fin A → Fin A → ℝ)
    (z : CommonLPVar A → ℝ) (g : Fin A) :
    (∑ j : CommonLPVar A, commonLP_A w (.inl (.inr g)) j * z j) =
      -∑ i : Fin A, commonLPMatrix z i g := by
  simp [commonLP_A, commonLPMatrix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Finset.sum_neg_distrib]

/-- The agent's common-gain constraint in the primal. -/
theorem commonLP_utility_eq {A : ℕ} (w : Fin A → Fin A → ℝ)
    (z : CommonLPVar A → ℝ) (i : Fin A) :
    (∑ j : CommonLPVar A, commonLP_A w (.inr i) j * z j) =
      crossValue w (commonLPMatrix z) i i - commonLPGain z := by
  simp [commonLP_A, commonLPMatrix, commonLPGain, crossValue,
    Fintype.sum_sum_type, Fintype.sum_prod_type, mul_comm]
  ring

/-- The primal objective is minus its declared common gain. -/
theorem commonLP_cost_eq {A : ℕ} (z : CommonLPVar A → ℝ) :
    (∑ j : CommonLPVar A, commonLP_c j * z j) = -commonLPGain z := by
  simp [commonLP_c, commonLPGain, Fintype.sum_sum_type]
  ring

/-- The dual constraint for one allocation entry. -/
theorem commonLP_dual_entry_eq {A : ℕ}
    (w : Fin A → Fin A → ℝ) (u : CommonLPRow A → ℝ)
    (i g : Fin A) :
    (∑ row : CommonLPRow A, u row * commonLP_A w row (.inl (i, g))) =
      -u (.inl (.inl i)) - u (.inl (.inr g)) +
        u (.inr i) * w i g := by
  simp [commonLP_A, Fintype.sum_sum_type]
  ring

/-- The positive free-gain column enforces total dual weight at least one. -/
theorem commonLP_dual_gainPlus_eq {A : ℕ}
    (w : Fin A → Fin A → ℝ) (u : CommonLPRow A → ℝ) :
    (∑ row : CommonLPRow A, u row * commonLP_A w row (.inr true)) =
      -∑ i : Fin A, u (.inr i) := by
  simp [commonLP_A, Fintype.sum_sum_type, Finset.sum_neg_distrib]

/-- The negative free-gain column enforces total dual weight at most one. -/
theorem commonLP_dual_gainMinus_eq {A : ℕ}
    (w : Fin A → Fin A → ℝ) (u : CommonLPRow A → ℝ) :
    (∑ row : CommonLPRow A, u row * commonLP_A w row (.inr false)) =
      ∑ i : Fin A, u (.inr i) := by
  simp [commonLP_A, Fintype.sum_sum_type]

/-- The finite standard-form dual objective. -/
theorem commonLP_dual_value_eq {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (u : CommonLPRow A → ℝ) :
    (∑ row : CommonLPRow A, u row * commonLP_b w x row) =
      -(∑ i : Fin A, u (.inl (.inl i))) -
        (∑ g : Fin A, u (.inl (.inr g))) +
        ∑ i : Fin A, u (.inr i) * crossValue w x i i := by
  simp [commonLP_b, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  ring


/-- Every standard-form feasible point gives a submatching and a common
gain dominated by its utilities. -/
theorem commonLP_submatching_of_feasible {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (z : CommonLPVar A → ℝ)
    (hA : ∀ row : CommonLPRow A,
      commonLP_b w x row ≤
        ∑ j : CommonLPVar A, commonLP_A w row j * z j)
    (hz : ∀ j : CommonLPVar A, 0 ≤ z j) :
    IsSubmatching (commonLPMatrix z) ∧
      (∀ i : Fin A,
        commonLPGain z ≤
          crossValue w (commonLPMatrix z) i i - crossValue w x i i) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i g
      exact hz (.inl (i, g))
    · intro i
      have hi := hA (.inl (.inl i))
      rw [commonLP_row_eq] at hi
      simp only [commonLP_b] at hi
      linarith
    · intro g
      have hg := hA (.inl (.inr g))
      rw [commonLP_column_eq] at hg
      simp only [commonLP_b] at hg
      linarith
  · intro i
    have hi := hA (.inr i)
    rw [commonLP_utility_eq] at hi
    simp only [commonLP_b] at hi
    linarith

/-- The source matching allocation with zero common gain is a feasible
standard-form primal point. -/
theorem commonLP_feasible_baseline {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x) :
    ∃ z : CommonLPVar A → ℝ,
      (∀ row : CommonLPRow A,
        commonLP_b w x row ≤
          ∑ j : CommonLPVar A, commonLP_A w row j * z j) ∧
      (∀ j : CommonLPVar A, 0 ≤ z j) := by
  let z : CommonLPVar A → ℝ
    | .inl (i, g) => x i g
    | .inr _ => 0
  refine ⟨z, ?_, ?_⟩
  · intro row
    cases row with
    | inl p =>
      cases p with
      | inl i =>
        rw [commonLP_row_eq]
        simp only [commonLP_b, commonLPMatrix]
        change -1 ≤ -∑ g : Fin A, x i g
        rw [hx.2.1 i]
      | inr g =>
        rw [commonLP_column_eq]
        simp only [commonLP_b, commonLPMatrix]
        change -1 ≤ -∑ i : Fin A, x i g
        rw [hx.2.2 g]
    | inr i =>
      rw [commonLP_utility_eq]
      simp [commonLP_b, commonLPMatrix, commonLPGain, z]
      change crossValue w x i i ≤ crossValue w x i i
      exact le_rfl
  · intro j
    cases j with
    | inl p =>
      rcases p with ⟨i, g⟩
      exact hx.1 i g
    | inr b => simp [z]


/-- The paper's `t*` bounds every feasible objective in the upper-bound
standard-form primal. -/
theorem commonLP_lowerBound_of_bddAbove {A : ℕ} (hApos : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g)
    (hx : IsMatchingFractional x)
    (hBounded : BddAbove {t : ℝ | FeasibleCommonGain w x t})
    (z : CommonLPVar A → ℝ)
    (hcon : ∀ row : CommonLPRow A,
      commonLP_b w x row ≤
        ∑ j : CommonLPVar A, commonLP_A w row j * z j)
    (hz : ∀ j : CommonLPVar A, 0 ≤ z j) :
    -commonGainSup w x ≤
      ∑ j : CommonLPVar A, commonLP_c j * z j := by
  obtain ⟨hsub, hgain⟩ := commonLP_submatching_of_feasible w x z hcon hz
  obtain ⟨y, hy, hdom⟩ := exists_matchingCompletion (commonLPMatrix z) hsub
  have hfeas : FeasibleCommonGain w x (commonLPGain z) := by
    refine ⟨y, hy, ?_⟩
    intro i
    have hmono := crossValue_mono_of_entrywise_le w (commonLPMatrix z) y
      hw hdom i
    linarith [hgain i]
  have hle : commonLPGain z ≤ commonGainSup w x :=
    le_csSup hBounded hfeas
  rw [commonLP_cost_eq]
  linarith

/-- Original unit-bound interface to the unchanged LP lower-bound proof. -/
theorem commonLP_lowerBound {A : ℕ} (hApos : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x)
    (z : CommonLPVar A → ℝ)
    (hcon : ∀ row : CommonLPRow A,
      commonLP_b w x row ≤
        ∑ j : CommonLPVar A, commonLP_A w row j * z j)
    (hz : ∀ j : CommonLPVar A, 0 ≤ z j) :
    -commonGainSup w x ≤
      ∑ j : CommonLPVar A, commonLP_c j * z j  := by
  exact commonLP_lowerBound_of_bddAbove hApos w x (fun i g => (hw i g).1) hx
    (feasibleCommonGain_bddAbove hApos w x hw hx) z hcon hz

end FairDivision.FE.Hardness
