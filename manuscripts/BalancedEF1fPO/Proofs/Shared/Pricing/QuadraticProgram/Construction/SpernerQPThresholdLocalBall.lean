import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFinObjectiveBox
import FairDivision.Computation.Optimization.Convexity.CoordinateConvexBallBox
import ArithmeticPrograms.QuadraticProgramming.DiagonalQPExplicitMarginParameters

/-!
# A quantitative ball in an FE selected-price QP threshold set

Move an arbitrary feasible real QP point toward the manuscript's explicit
strict rational point, then perturb each coordinate by a small rationally
specified radius. The row and objective budgets come from input-derived
boxes. This is the local geometric premise for the normalized ellipsoid
search; the dyadic radius and costed solver remain separate.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace FairDivision.FE

open FairDivision.Optimization

/-- The FE-specific row and objective bounds give an actual coordinate ball
inside every QP threshold with a positive objective margin. -/
theorem spernerQPFinThreshold_local_ball {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho lam V : ℚ)
    (w : Fin n → ℚ) (hV : 0 ≤ V) (hlam : 0 ≤ lam)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (x : Fin (spernerQPVarCount n m) → ℝ)
    (hx : ∀ i : Fin (spernerQPRowCount n m),
      (∑ j : Fin (spernerQPVarCount n m),
        (spernerQPFinUpperMatrix i j : ℝ) * x j) ≤
          (spernerQPFinUpperBound v rho (4 * V + 1) w i : ℝ))
    (t : ℚ)
    (hmargin : diagonalQuadraticRealObjective
        (spernerQPFinQuadratic lam) spernerQPFinLinear x + epsilon ≤
          (t : ℝ)) :
    let z : Fin (spernerQPVarCount n m) → ℝ := fun j =>
      (spernerQPVarValue
        (spernerQPStrictPoint n m (4 * V + 1))
        ((spernerQPVarFinEquiv n m).symm j) : ℝ)
    let B : ℝ := (4 * V + 1 : ℚ) + 1
    let Q : ℝ := |(lam : ℝ)|
    let C : ℝ := max (((m / n : ℕ) : ℝ)) 1
    let F : ℝ := (spernerQPVarCount n m : ℝ) *
      (Q * B^2 + C * B)
    let θ : ℝ := diagonalQPMarginWeight epsilon F
    let δ : ℝ := diagonalQPMarginRadius
      (spernerQPVarCount n m) epsilon (1 / 4) F
      (spernerQPVarCount n m : ℝ) B Q C
    ∀ y : Fin (spernerQPVarCount n m) → ℝ,
      (∀ j, |y j - ((1 - θ) * x j + θ * z j)| ≤ δ) →
      (∀ i : Fin (spernerQPRowCount n m),
        (∑ j : Fin (spernerQPVarCount n m),
          (spernerQPFinUpperMatrix i j : ℝ) * y j) ≤
            (spernerQPFinUpperBound v rho (4 * V + 1) w i : ℝ)) ∧
      diagonalQuadraticRealObjective
        (spernerQPFinQuadratic lam) spernerQPFinLinear y ≤
          (t : ℝ) := by
  dsimp only
  intro y hdist
  let d := spernerQPVarCount n m
  let M₀ : ℚ := 4 * V + 1
  let z : Fin d → ℝ := fun j =>
    (spernerQPVarValue
      (spernerQPStrictPoint n m M₀)
      ((spernerQPVarFinEquiv n m).symm j) : ℝ)
  let B : ℝ := (M₀ : ℝ) + 1
  let Q : ℝ := |(lam : ℝ)|
  let C : ℝ := max (((m / n : ℕ) : ℝ)) 1
  let F : ℝ := (d : ℝ) * (Q * B^2 + C * B)
  let θ : ℝ := diagonalQPMarginWeight epsilon F
  let δ : ℝ := diagonalQPMarginRadius d epsilon (1 / 4) F
    (d : ℝ) B Q C
  have hM₀ : (0 : ℝ) ≤ (M₀ : ℝ) := by
    have hrat : (0 : ℚ) ≤ M₀ := by dsimp [M₀]; linarith
    exact_mod_cast hrat
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hQ : 0 ≤ Q := abs_nonneg _
  have hC : 0 ≤ C :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  have hF : 0 ≤ F := by
    dsimp [F]
    positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hparams := diagonalQPMarginParameters_budget d epsilon
    (1 / 4 : ℝ) F (d : ℝ) B Q C
    hepsilon (by norm_num) hF hd hB hQ hC
  rcases hparams with
    ⟨hθpos, hθone, hδpos, hδone, hrowBudget, hmove, hperturb⟩
  have hxboxM₀ : ∀ j : Fin d, |x j| ≤ (M₀ : ℝ) := by
    exact spernerQPFinFeasible_abs_le v rho M₀ w x hx
  have hxbox : ∀ j : Fin d, |x j| ≤ B := by
    intro j
    have hj := hxboxM₀ j
    dsimp [B]
    linarith
  have hzslack (i : Fin (spernerQPRowCount n m)) :
      (∑ j : Fin d,
        (spernerQPFinUpperMatrix i j : ℝ) * z j) +
          (1 / 4 : ℝ) ≤
        (spernerQPFinUpperBound v rho M₀ w i : ℝ) := by
    exact spernerQPFinStrictPoint_slack
      v rho w V hV hweighted i
  have hzfeas (i : Fin (spernerQPRowCount n m)) :
      (∑ j : Fin d,
        (spernerQPFinUpperMatrix i j : ℝ) * z j) ≤
        (spernerQPFinUpperBound v rho M₀ w i : ℝ) := by
    linarith [hzslack i]
  have hzboxM₀ : ∀ j : Fin d, |z j| ≤ (M₀ : ℝ) := by
    exact spernerQPFinFeasible_abs_le v rho M₀ w z hzfeas
  have hzbox : ∀ j : Fin d, |z j| ≤ B := by
    intro j
    have hj := hzboxM₀ j
    dsimp [B]
    linarith
  have hqnonneg : ∀ j : Fin d,
      0 ≤ spernerQPFinQuadratic lam j := by
    intro j
    cases hcol : (spernerQPVarFinEquiv n m).symm j with
    | xi i =>
        simpa [spernerQPFinQuadratic,
          spernerQPQuadratic, hcol] using hlam
    | price g =>
        simpa [spernerQPFinQuadratic,
          spernerQPQuadratic, hcol] using hlam
    | positiveXi i =>
        simp [spernerQPFinQuadratic,
          spernerQPQuadratic, hcol]
  have hcenterBox : ∀ j : Fin d,
      |(1 - θ) * x j + θ * z j| ≤ B := by
    intro j
    exact coordinate_convex_combination_abs_le
      x z θ B hθpos.le hθone hB hxbox hzbox j
  have hyBox : ∀ j : Fin d, |y j| ≤ B := by
    intro j
    have hj := coordinate_near_convex_combination_abs_le
      x z y θ δ (M₀ : ℝ) hθpos.le hθone hM₀ hδone
      hxboxM₀ hzboxM₀ hdist j
    simpa only [B] using hj
  have hqbound : ∀ j : Fin d,
      |(spernerQPFinQuadratic lam j : ℝ)| ≤ Q := by
    intro j
    exact spernerQPFinQuadratic_abs_le lam j
  have hcbound : ∀ j : Fin d,
      |(spernerQPFinLinear j : ℝ)| ≤ C := by
    intro j
    exact spernerQPFinLinear_abs_le j
  have hfx0 := diagonalQuadraticRealObjective_abs_le_of_box
    (spernerQPFinQuadratic lam) spernerQPFinLinear x
    B Q C hB hQ hC hxbox hqbound hcbound
  have hfz0 := diagonalQuadraticRealObjective_abs_le_of_box
    (spernerQPFinQuadratic lam) spernerQPFinLinear z
    B Q C hB hQ hC hzbox hqbound hcbound
  have hradius (i : Fin (spernerQPRowCount n m)) :
      (∑ j : Fin d,
        |(spernerQPFinUpperMatrix i j : ℝ)|) * δ ≤
          θ * (1 / 4 : ℝ) := by
    calc
      (∑ j : Fin d,
        |(spernerQPFinUpperMatrix i j : ℝ)|) * δ ≤
          (d : ℝ) * δ :=
            mul_le_mul_of_nonneg_right
              (spernerQPFinUpperMatrix_row_l1 i) hδpos.le
      _ ≤ θ * (1 / 4 : ℝ) := hrowBudget
  have hresult := diagonalQPThreshold_linf_ball_of_margin
    (fun i j => (spernerQPFinUpperMatrix i j : ℝ))
    (fun i => (spernerQPFinUpperBound v rho M₀ w i : ℝ))
    (spernerQPFinQuadratic lam) spernerQPFinLinear
    x z y θ (1 / 4 : ℝ) δ epsilon F B Q C (t : ℝ)
    hqnonneg hθpos.le hθone hB hδpos.le hF
    hx hzslack hradius hcenterBox
    hyBox
    hqbound hcbound hdist hfx0 hfz0 hmove hperturb hmargin
  exact hresult

end FairDivision.FE
