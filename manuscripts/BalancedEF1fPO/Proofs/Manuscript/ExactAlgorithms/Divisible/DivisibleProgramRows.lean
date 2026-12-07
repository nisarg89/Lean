import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleRationalProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignWithWeakBounds

/-!
# Weak rational rows for the divisible supported-pair program

The manuscript's equal-mass, envy, and support conditions are all finite
rational weak inequalities. This row format lets the existing rational
feasibility transfer turn a real feasible allocation into a rational one.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The seven families of rational weak inequalities in the supported-face
allocation program. The lower and upper rows encode each equality. -/
inductive DivisibleProgramRow (n m : ℕ)
  | nonneg (i : Fin n) (g : Fin m)
  | columnLower (g : Fin m)
  | columnUpper (g : Fin m)
  | rowLower (i : Fin n)
  | rowUpper (i : Fin n)
  | envy (i j : Fin n)
  | supported (i : Fin n) (g : Fin m)
  deriving Fintype, DecidableEq

/-- The rational adjusted-score maximizer test for one agent-item pair. -/
def IsRationalMaximizer {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (i : Fin n) (g : Fin m) : Prop :=
  ∀ j : Fin n, β j * v j g - ζ j ≤ β i * v i g - ζ i

instance decidableIsRationalMaximizer {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (i : Fin n) (g : Fin m) :
    Decidable (IsRationalMaximizer v β ζ i g) := by
  unfold IsRationalMaximizer
  infer_instance

/-- Rational coefficient of one weak inequality. -/
def divisibleProgramA {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ) :
    DivisibleProgramRow n m → (Fin n × Fin m) → ℚ
  | .nonneg i g, k => if k = (i, g) then 1 else 0
  | .columnLower g, k => if k.2 = g then 1 else 0
  | .columnUpper g, k => if k.2 = g then -1 else 0
  | .rowLower i, k => if k.1 = i then 1 else 0
  | .rowUpper i, k => if k.1 = i then -1 else 0
  | .envy i j, k =>
      (if k.1 = i then v i k.2 else 0) -
        (if k.1 = j then v i k.2 else 0)
  | .supported i g, k =>
      if IsRationalMaximizer v β ζ i g then 0
      else if k = (i, g) then -1 else 0

/-- Right-hand side of one rational weak inequality. -/
def divisibleProgramB {n m : ℕ}
    (β ζ : Fin n → ℚ) : DivisibleProgramRow n m → ℚ
  | .nonneg _ _ => 0
  | .columnLower _ => 1
  | .columnUpper _ => -1
  | .rowLower _ => (m : ℚ) / (n : ℚ)
  | .rowUpper _ => -((m : ℚ) / (n : ℚ))
  | .envy _ _ => 0
  | .supported _ _ => 0

/-- The column lower row evaluates to the corresponding item mass. -/
theorem divisibleProgramA_columnLower {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n × Fin m → ℝ) (g : Fin m) :
    (∑ k : Fin n × Fin m,
      (divisibleProgramA v β ζ (.columnLower g) k : ℝ) * x k) =
      ∑ i : Fin n, x (i, g) := by
  simp [divisibleProgramA, Fintype.sum_prod_type, apply_ite, ite_mul,
    Fintype.sum_ite_eq']

/-- The column upper row is the negative item mass. -/
theorem divisibleProgramA_columnUpper {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n × Fin m → ℝ) (g : Fin m) :
    (∑ k : Fin n × Fin m,
      (divisibleProgramA v β ζ (.columnUpper g) k : ℝ) * x k) =
      -(∑ i : Fin n, x (i, g)) := by
  simp [divisibleProgramA, Fintype.sum_prod_type,
    apply_ite, ite_mul, Fintype.sum_ite_eq', Finset.sum_neg_distrib]

/-- The row lower equation evaluates to the agent's mass. -/
theorem divisibleProgramA_rowLower {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n × Fin m → ℝ) (i : Fin n) :
    (∑ k : Fin n × Fin m,
      (divisibleProgramA v β ζ (.rowLower i) k : ℝ) * x k) =
      ∑ g : Fin m, x (i, g) := by
  simp only [divisibleProgramA, Fintype.sum_prod_type]
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The row upper equation is the negative agent mass. -/
theorem divisibleProgramA_rowUpper {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n × Fin m → ℝ) (i : Fin n) :
    (∑ k : Fin n × Fin m,
      (divisibleProgramA v β ζ (.rowUpper i) k : ℝ) * x k) =
      -(∑ g : Fin m, x (i, g)) := by
  simp only [divisibleProgramA, Fintype.sum_prod_type]
  simp only [apply_ite, Rat.cast_neg, Rat.cast_one, Rat.cast_zero,
    ite_mul, neg_one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_neg_distrib]

/-- The envy row is own utility minus the value of another row. -/
theorem divisibleProgramA_envy {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n × Fin m → ℝ) (i j : Fin n) :
    (∑ k : Fin n × Fin m,
      (divisibleProgramA v β ζ (.envy i j) k : ℝ) * x k) =
      (∑ g : Fin m, x (i, g) * (v i g : ℝ)) -
        ∑ g : Fin m, x (j, g) * (v i g : ℝ) := by
  have hselect (r : Fin n) :
      (∑ k : Fin n × Fin m,
        (if k.1 = r then (v i k.2 : ℝ) else 0) * x k) =
        ∑ g : Fin m, x (r, g) * (v i g : ℝ) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [ite_mul, mul_comm]
  have hpoint (k : Fin n × Fin m) :
      (divisibleProgramA v β ζ (.envy i j) k : ℝ) =
        (if k.1 = i then (v i k.2 : ℝ) else 0) -
          (if k.1 = j then (v i k.2 : ℝ) else 0) := by
    by_cases hi : k.1 = i <;> by_cases hj : k.1 = j <;>
      by_cases hij : i = j <;>
      simp [divisibleProgramA, hi, hj, hij, eq_comm]
  calc
    (∑ k : Fin n × Fin m,
      (divisibleProgramA v β ζ (.envy i j) k : ℝ) * x k) =
        (∑ k : Fin n × Fin m,
          (if k.1 = i then (v i k.2 : ℝ) else 0) * x k) -
        ∑ k : Fin n × Fin m,
          (if k.1 = j then (v i k.2 : ℝ) else 0) * x k := by
            simp only [hpoint, sub_mul, Finset.sum_sub_distrib]
    _ = _ := by rw [hselect i, hselect j]

/-- A real equal-mass, envy-free allocation supported on the chosen
rational comparison face satisfies every rational weak LP row. -/
theorem divisibleProgram_real_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (x : Fin n → Fin m → ℝ)
    (hmass : IsEqualMassFractional x)
    (hef : IsDivisibleEF (fun i g => (v i g : ℝ)) x)
    (hsupport : IsSupportedFace (fun i g => (v i g : ℝ))
      (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) x) :
    ∀ row : DivisibleProgramRow n m,
      (divisibleProgramB β ζ row : ℝ) ≤
        ∑ k : Fin n × Fin m,
          (divisibleProgramA v β ζ row k : ℝ) * x k.1 k.2 := by
  classical
  intro row
  cases row with
  | nonneg i g =>
      simpa [divisibleProgramA, divisibleProgramB,
        apply_ite, ite_mul, Fintype.sum_ite_eq'] using hmass.1 i g
  | columnLower g =>
      rw [divisibleProgramA_columnLower]
      simpa [divisibleProgramB, hmass.2.1 g]
  | columnUpper g =>
      rw [divisibleProgramA_columnUpper]
      simpa [divisibleProgramB, hmass.2.1 g]
  | rowLower i =>
      rw [divisibleProgramA_rowLower]
      simpa [divisibleProgramB, hmass.2.2 i]
  | rowUpper i =>
      rw [divisibleProgramA_rowUpper]
      simpa [divisibleProgramB, hmass.2.2 i]
  | envy i j =>
      rw [divisibleProgramA_envy]
      have h := hef i j
      unfold fractionalValue at h
      simpa only [divisibleProgramB, Prod.fst, Prod.snd,
        Rat.cast_zero] using (sub_nonneg.mpr h)
  | supported i g =>
      by_cases hmax : IsRationalMaximizer v β ζ i g
      · simp [divisibleProgramA, divisibleProgramB, hmax]
      · have hzero : x i g = 0 := by
          by_contra hne
          apply hmax
          intro j
          have hj := hsupport i g hne j
          change (β j : ℝ) * (v j g : ℝ) - (ζ j : ℝ) ≤
            (β i : ℝ) * (v i g : ℝ) - (ζ i : ℝ) at hj
          exact_mod_cast hj
        simpa [divisibleProgramA, divisibleProgramB, hmax,
          hzero, apply_ite, ite_mul, Fintype.sum_ite_eq']

end FairDivision.FE
