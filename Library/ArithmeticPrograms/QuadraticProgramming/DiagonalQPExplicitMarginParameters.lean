import ArithmeticPrograms.QuadraticProgramming.DiagonalQPThresholdMarginBall

/-!
# Explicit margin parameters for a diagonal-QP threshold ball

A strict point with row slack sigma is moved toward a feasible optimizer by
theta. A coordinate perturbation of size delta then preserves every row and
the quadratic threshold. These formulas are rational whenever their inputs
are rational. Their binary-length bounds are a separate runtime lemma.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Weight of the move toward a uniformly strict feasible point. -/
noncomputable def diagonalQPMarginWeight (epsilon F : ℝ) : ℝ :=
  min 1 (epsilon / (4 * (F + 1)))

/-- Coordinate radius after row and objective budgets are accounted for. -/
noncomputable def diagonalQPMarginRadius (d : ℕ)
    (epsilon sigma F H B Q C : ℝ) : ℝ :=
  let θ := diagonalQPMarginWeight epsilon F
  let K := Q * (2 * B) + C
  min 1 (min (θ * sigma / (H + 1))
    (epsilon / (2 * ((d : ℝ) + 1) * (K + 1))))

/-- The explicit formulas satisfy the quantitative hypotheses of the
coordinate-ball theorem. -/
theorem diagonalQPMarginParameters_budget
    (d : ℕ) (epsilon sigma F H B Q C : ℝ)
    (hepsilon : 0 < epsilon) (hsigma : 0 < sigma)
    (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hC : 0 ≤ C) :
    let θ := diagonalQPMarginWeight epsilon F
    let δ := diagonalQPMarginRadius d epsilon sigma F H B Q C
    0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      H * δ ≤ θ * sigma ∧
      2 * F * θ ≤ epsilon / 2 ∧
      (d : ℝ) * ((Q * (2 * B) + C) * δ) ≤ epsilon / 2 := by
  dsimp [diagonalQPMarginWeight, diagonalQPMarginRadius]
  let θ := min (1 : ℝ) (epsilon / (4 * (F + 1)))
  let K := Q * (2 * B) + C
  let δ := min (1 : ℝ) (min (θ * sigma / (H + 1))
    (epsilon / (2 * ((d : ℝ) + 1) * (K + 1))))
  have hθpos : 0 < θ := by
    dsimp [θ]
    exact lt_min (by norm_num) (div_pos hepsilon (by positivity))
  have hθone : θ ≤ 1 := by exact min_le_left _ _
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hdenRow : 0 < H + 1 := by linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdenObj : 0 <
      2 * ((d : ℝ) + 1) * (K + 1) := by positivity
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num)
      (lt_min (div_pos (mul_pos hθpos hsigma) hdenRow)
        (div_pos hepsilon hdenObj))
  have hδone : δ ≤ 1 := by exact min_le_left _ _
  have hδrow : δ ≤ θ * sigma / (H + 1) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδobj : δ ≤ epsilon /
      (2 * ((d : ℝ) + 1) * (K + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hθobj : θ ≤ epsilon / (4 * (F + 1)) :=
    min_le_right _ _
  have hrowBudget : δ * (H + 1) ≤ θ * sigma :=
    (le_div_iff₀ hdenRow).mp hδrow
  have hweightBudget : θ * (4 * (F + 1)) ≤ epsilon :=
    (le_div_iff₀ (by positivity : 0 < 4 * (F + 1))).mp hθobj
  have hobjectiveBudget :
      δ * (2 * ((d : ℝ) + 1) * (K + 1)) ≤ epsilon :=
    (le_div_iff₀ hdenObj).mp hδobj
  have hrow : H * δ ≤ θ * sigma := by
    nlinarith [hrowBudget]
  have hmove : 2 * F * θ ≤ epsilon / 2 := by
    nlinarith [hweightBudget, mul_nonneg hF hθpos.le]
  have hperturb : (d : ℝ) * (K * δ) ≤ epsilon / 2 := by
    have hshape : (d : ℝ) * K ≤ ((d : ℝ) + 1) * (K + 1) := by
      nlinarith
    have hscaled := mul_le_mul_of_nonneg_right hshape hδpos.le
    nlinarith [hobjectiveBudget, hscaled]
  exact ⟨hθpos, hθone, hδpos, hδone, hrow, hmove,
    by simpa only [K] using hperturb⟩

end FairDivision.Optimization
