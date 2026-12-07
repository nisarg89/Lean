import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQP
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalShiftedLabel
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.AffineWitnessBranches

/-!
# Concrete affine matrix for the FE selected-price quadratic program

These are exactly the manuscript's `Ay ≥ b₀ + Bw` rows. The row and
variable types are finite and depend only on the instance dimensions.
The query enters solely through `SpernerQPRhs.eval`; no row or coefficient
is chosen from the numerical query point. The generic active-set KKT
region can later use a fixed enumeration of these types.

The fixed-row encoding and its focused standard-axiom audit compile.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The three coordinate families of the selected-price QP. -/
inductive SpernerQPVar (n m : ℕ) where
  | xi : Fin n → SpernerQPVar n m
  | price : Fin m → SpernerQPVar n m
  | positiveXi : Fin n → SpernerQPVar n m
  deriving DecidableEq, Fintype

/-- A fixed, query-independent enumeration of the three variable
families as a disjoint sum. -/
def spernerQPVarSumEquiv (n m : ℕ) :
    SpernerQPVar n m ≃ Fin n ⊕ (Fin m ⊕ Fin n) where
  toFun
    | .xi i => Sum.inl i
    | .price g => Sum.inr (Sum.inl g)
    | .positiveXi i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl i => .xi i
    | Sum.inr (Sum.inl g) => .price g
    | Sum.inr (Sum.inr i) => .positiveXi i
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    intro x
    cases x with
    | inl i => rfl
    | inr x =>
        cases x <;> rfl

/-- Split a finite QP variable sum into the potential, price, and
positive-part coordinate sums using Mathlib's `Fintype.sum_sum_type`. -/
theorem spernerQPVar_sum {n m : ℕ}
    {K : Type*} [AddCommMonoid K]
    (f : SpernerQPVar n m → K) :
    (∑ col : SpernerQPVar n m, f col) =
      (∑ i : Fin n, f (.xi i)) +
        (∑ g : Fin m, f (.price g)) +
          (∑ i : Fin n, f (.positiveXi i)) := by
  calc
    (∑ col : SpernerQPVar n m, f col) =
        ∑ x : Fin n ⊕ (Fin m ⊕ Fin n),
          f ((spernerQPVarSumEquiv n m).symm x) := by
            exact Fintype.sum_equiv (spernerQPVarSumEquiv n m)
              f _ (by intro col; simp)
    _ = _ := by
      simp [Fintype.sum_sum_type, spernerQPVarSumEquiv, add_assoc]

/-- One row for each literal inequality in the manuscript's QP. -/
inductive SpernerQPRow (n m : ℕ) where
  | dual : Fin n → Fin m → SpernerQPRow n m
  | xiLower : Fin n → SpernerQPRow n m
  | xiUpper : Fin n → SpernerQPRow n m
  | priceLower : Fin m → SpernerQPRow n m
  | priceUpper : Fin m → SpernerQPRow n m
  | positiveLower : Fin n → SpernerQPRow n m
  | positiveUpper : Fin n → SpernerQPRow n m
  | positiveAboveXi : Fin n → SpernerQPRow n m
  deriving DecidableEq, Fintype

/-- The QP point as a single finite coordinate vector. -/
def spernerQPVarValue {n m : ℕ} (y : SpernerRationalQPPoint n m) :
    SpernerQPVar n m → ℚ
  | .xi i => y.xi i
  | .price g => y.price g
  | .positiveXi i => y.positiveXi i

/-- The constant coefficient of a fixed QP inequality row. -/
def spernerQPRowCoefficient {n m : ℕ}
    (row : SpernerQPRow n m) (col : SpernerQPVar n m) : ℚ :=
  match row, col with
  | .dual i _, .xi j => if i = j then 1 else 0
  | .dual _ g, .price h => if g = h then 1 else 0
  | .xiLower i, .xi j => if i = j then 1 else 0
  | .xiUpper i, .xi j => if i = j then -1 else 0
  | .priceLower g, .price h => if g = h then 1 else 0
  | .priceUpper g, .price h => if g = h then -1 else 0
  | .positiveLower i, .positiveXi j => if i = j then 1 else 0
  | .positiveUpper i, .positiveXi j => if i = j then -1 else 0
  | .positiveAboveXi i, .positiveXi j => if i = j then 1 else 0
  | .positiveAboveXi i, .xi j => if i = j then -1 else 0
  | _, _ => 0

/-- Every right-hand side is affine in the rational query weights. -/
def spernerQPRhs {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ) :
    SpernerQPRow n m → RationalAffine n
  | .dual i g => (membershipWeightAffine n rho i).smul (v i g)
  | .xiLower _ => RationalAffine.const n (-M₀)
  | .xiUpper _ => RationalAffine.const n (-M₀)
  | .priceLower _ => RationalAffine.const n (-M₀)
  | .priceUpper _ => RationalAffine.const n (-M₀)
  | .positiveLower _ => RationalAffine.const n 0
  | .positiveUpper _ => RationalAffine.const n (-M₀)
  | .positiveAboveXi _ => RationalAffine.const n 0

/-- The diagonal quadratic coefficient in `½ yᵀQy+cᵀy`. -/
def spernerQPQuadratic {n m : ℕ} (lam : ℚ) :
    SpernerQPVar n m → ℚ
  | .xi _ => 2 * lam
  | .price _ => 2 * lam
  | .positiveXi _ => 0

/-- The linear objective coefficient in `½ yᵀQy+cᵀy`. -/
def spernerQPLinear {n m : ℕ} : SpernerQPVar n m → ℚ
  | .xi _ => ((m / n : ℕ) : ℚ)
  | .price _ => 1
  | .positiveXi _ => 1

/-- The canonical diagonal form to be passed to the existing KKT
sufficiency theorem after a fixed finite enumeration of variables. -/
def spernerQPMatrixObjective {n m : ℕ}
    (lam : ℚ) (y : SpernerRationalQPPoint n m) : ℚ :=
  ∑ col : SpernerQPVar n m,
    (spernerQPQuadratic lam col * (spernerQPVarValue y col)^2 / 2 +
      spernerQPLinear col * spernerQPVarValue y col)

/-- The only nonconstant RHS rows are the weighted dual inequalities. -/
theorem spernerQPRhs_dual_eval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (i : Fin n) (g : Fin m) :
    (spernerQPRhs v rho M₀ (.dual i g)).eval w =
      spernerRationalWeight n rho w i * v i g := by
  simp [spernerQPRhs, RationalAffine.eval_smul,
    membershipWeightAffine_eval, spernerRationalWeight]
  ring

/-- The literal left-hand side of each QP inequality. The coefficient
matrix above is its fixed linear representation. -/
def spernerQPRowValue {n m : ℕ}
    (row : SpernerQPRow n m) (y : SpernerRationalQPPoint n m) : ℚ :=
  match row with
  | .dual i g => y.xi i + y.price g
  | .xiLower i => y.xi i
  | .xiUpper i => -y.xi i
  | .priceLower g => y.price g
  | .priceUpper g => -y.price g
  | .positiveLower i => y.positiveXi i
  | .positiveUpper i => -y.positiveXi i
  | .positiveAboveXi i => y.positiveXi i - y.xi i

/-- Every displayed row value is exactly multiplication by the fixed
coefficient matrix, with no query-dependent coefficients. -/
theorem spernerQPRowValue_eq_matrix {n m : ℕ}
    (row : SpernerQPRow n m) (y : SpernerRationalQPPoint n m) :
    spernerQPRowValue row y =
      ∑ col : SpernerQPVar n m,
        spernerQPRowCoefficient row col * spernerQPVarValue y col := by
  cases row <;>
    simp [spernerQPRowValue, spernerQPVar_sum,
      spernerQPRowCoefficient, spernerQPVarValue,
      Finset.sum_add_distrib, mul_ite] <;> ring

/-- The diagonal matrix objective is the literal manuscript objective. -/
theorem spernerQPMatrixObjective_eq {n m : ℕ}
    (lam : ℚ) (y : SpernerRationalQPPoint n m) :
    spernerQPMatrixObjective lam y =
      spernerRationalQPObjective lam y := by
  have hxi : (∑ x : Fin n, lam * y.xi x ^ 2) =
      lam * ∑ x : Fin n, y.xi x ^ 2 := by
    exact (Finset.mul_sum Finset.univ
      (fun x : Fin n => y.xi x ^ 2) lam).symm
  have hprice : (∑ x : Fin m, lam * y.price x ^ 2) =
      lam * ∑ x : Fin m, y.price x ^ 2 := by
    exact (Finset.mul_sum Finset.univ
      (fun x : Fin m => y.price x ^ 2) lam).symm
  simp [spernerQPMatrixObjective, spernerQPVar_sum,
    spernerQPQuadratic, spernerQPLinear, spernerQPVarValue,
    spernerRationalQPObjective, Finset.sum_add_distrib]
  simp_rw [show ∀ a : ℚ, 2 * lam * a ^ 2 / 2 =
    lam * a ^ 2 by intro a; ring]
  rw [hxi, hprice]
  ring

/-- The concrete query-independent matrix inequality system. -/
def SpernerQPMatrixFeasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m) : Prop :=
  ∀ row : SpernerQPRow n m,
    (spernerQPRhs v rho M₀ row).eval w ≤
      spernerQPRowValue row y


/-- The fixed affine rows express exactly the manuscript's QP constraints. -/
theorem spernerQPMatrixFeasible_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m) :
    SpernerQPMatrixFeasible v rho M₀ w y ↔
      SpernerRationalQPFeasible v
        (spernerRationalWeight n rho w) M₀ y := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i g
      simpa only [spernerQPRhs_dual_eval, spernerQPRowValue] using
        h (.dual i g)
    · intro i
      have hlo : -M₀ ≤ y.xi i := by
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using h (.xiLower i)
      have hhi : -M₀ ≤ -y.xi i := by
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using h (.xiUpper i)
      exact abs_le.mpr ⟨hlo, by linarith⟩
    · intro g
      have hlo : -M₀ ≤ y.price g := by
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using h (.priceLower g)
      have hhi : -M₀ ≤ -y.price g := by
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using h (.priceUpper g)
      exact abs_le.mpr ⟨hlo, by linarith⟩
    · intro i
      have hzero : 0 ≤ y.positiveXi i := by
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using h (.positiveLower i)
      have hupper : -M₀ ≤ -y.positiveXi i := by
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using h (.positiveUpper i)
      have habove : 0 ≤ y.positiveXi i - y.xi i := by
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using h (.positiveAboveXi i)
      exact ⟨hzero, by linarith, by linarith⟩
  · rintro ⟨hdual, hxi, hp, hu⟩ row
    cases row with
    | dual i g =>
        simpa only [spernerQPRhs_dual_eval, spernerQPRowValue] using
          hdual i g
    | xiLower i =>
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using (abs_le.mp (hxi i)).1
    | xiUpper i =>
        have h := (abs_le.mp (hxi i)).2
        simp only [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue]
        linarith
    | priceLower g =>
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using (abs_le.mp (hp g)).1
    | priceUpper g =>
        have h := (abs_le.mp (hp g)).2
        simp only [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue]
        linarith
    | positiveLower i =>
        simpa [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue] using (hu i).1
    | positiveUpper i =>
        have h := (hu i).2.1
        simp only [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue]
        linarith
    | positiveAboveXi i =>
        have h := (hu i).2.2
        simp only [spernerQPRhs, RationalAffine.eval_const,
          spernerQPRowValue]
        linarith


/-- A query-independent active-set certificate for the *concrete* FE QP.
The multiplier and active row indices are finite data. Its equations are
rational and affine in the query. KKT sufficiency and existence of a
certificate for the chosen optimum are separate theorems to prove. -/
structure SpernerRationalQPKKT {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m) where
  active : Finset (SpernerQPRow n m)
  multiplier : SpernerQPRow n m → ℚ
  feasible : SpernerQPMatrixFeasible v rho M₀ w y
  multiplier_nonneg : ∀ row ∈ active, 0 ≤ multiplier row
  tight : ∀ row ∈ active,
    spernerQPRowValue row y = (spernerQPRhs v rho M₀ row).eval w
  stationary : ∀ col : SpernerQPVar n m,
    spernerQPQuadratic lam col * spernerQPVarValue y col +
      spernerQPLinear col =
        ∑ row ∈ active,
          multiplier row * spernerQPRowCoefficient row col


end FairDivision.FE
