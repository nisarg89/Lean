import Mathlib.Tactic

/-!
# Rational three-shell displacement around an interior routed segment

This follows the forward/normal/backward/default interpolation of
Rubinstein, arXiv:1606.04550, §3.2, equation (1). Squared rational distance
selects the three shells, so no square-root primitive is needed. The
successive blends use orthogonal directions: tangent/normal,
normal/negative tangent, then negative tangent/default height direction.
The normal and default directions need not be orthogonal to one another.
Every profile value has squared length at least 1/16 under the explicit
quarter squared-length bounds. The result is local: endpoint tapering,
corner cuts and the outer boundary patch are separate geometric stages.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace ThreeShellField

open scoped BigOperators

/-- Rational finite dot product, with no analytic normalization. -/
def dot {D : ℕ} (v w : Fin D → ℚ) : ℚ := ∑ i, v i * w i

def squareNorm {D : ℕ} (v : Fin D → ℚ) : ℚ := ∑ i, (v i) ^ 2

def scaled {D : ℕ} (a : ℚ) (v : Fin D → ℚ) : Fin D → ℚ := fun i => a * v i

def blend {D : ℕ} (a : ℚ) (v : Fin D → ℚ) (b : ℚ) (w : Fin D → ℚ) : Fin D → ℚ :=
  fun i => a * v i + b * w i

theorem dot_comm {D : ℕ} (v w : Fin D → ℚ) : dot v w = dot w v := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_scaled_left {D : ℕ} (a : ℚ) (v w : Fin D → ℚ) :
    dot (scaled a v) w = a * dot v w := by
  simp only [dot, scaled, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_scaled_right {D : ℕ} (a : ℚ) (v w : Fin D → ℚ) :
    dot v (scaled a w) = a * dot v w := by
  rw [dot_comm, dot_scaled_left, dot_comm w v]

theorem squareNorm_nonnegative {D : ℕ} (v : Fin D → ℚ) : 0 ≤ squareNorm v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coordinate_square_le {D : ℕ} (v : Fin D → ℚ) (i : Fin D) :
    (v i) ^ 2 ≤ squareNorm v :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Exact finite Pythagorean expansion for a rational two-vector blend. -/
theorem squareNorm_blend {D : ℕ} (a b : ℚ) (v w : Fin D → ℚ) :
    squareNorm (blend a v b w) =
      a ^ 2 * squareNorm v + 2 * a * b * dot v w + b ^ 2 * squareNorm w := by
  calc
    _ = ∑ i : Fin D, (a ^ 2 * (v i) ^ 2 + 2 * a * b * (v i * w i) + b ^ 2 * (w i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [blend]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, squareNorm, dot]

theorem squareNorm_scaled {D : ℕ} (a : ℚ) (v : Fin D → ℚ) :
    squareNorm (scaled a v) = a ^ 2 * squareNorm v := by
  unfold squareNorm scaled
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A half-size coefficient of a quarter-square-length orthogonal
component already supplies the uniform 1/16 squared displacement. -/
theorem orthogonal_large_left {D : ℕ} (v w : Fin D → ℚ) (a b : ℚ)
    (hOrthogonal : dot v w = 0) (hV : 1 / 4 ≤ squareNorm v) (hA : 1 / 2 ≤ a) :
    1 / 16 ≤ squareNorm (blend a v b w) := by
  rw [squareNorm_blend, hOrthogonal]
  have hASquare : (1 : ℚ) / 4 ≤ a ^ 2 := by nlinarith
  have hPart : (1 : ℚ) / 16 ≤ a ^ 2 * squareNorm v := by
    have hMul := mul_le_mul hASquare hV (by norm_num : (0 : ℚ) ≤ 1 / 4) (sq_nonneg a)
    norm_num at hMul
    exact hMul
  have hOther : 0 ≤ b ^ 2 * squareNorm w :=
    mul_nonneg (sq_nonneg b) (squareNorm_nonnegative w)
  nlinarith

theorem orthogonal_large_right {D : ℕ} (v w : Fin D → ℚ) (a b : ℚ)
    (hOrthogonal : dot v w = 0) (hW : 1 / 4 ≤ squareNorm w) (hB : 1 / 2 ≤ b) :
    1 / 16 ≤ squareNorm (blend a v b w) := by
  have hSwap : blend a v b w = blend b w a v := by funext i; dsimp [blend]; ring
  rw [hSwap]
  exact orthogonal_large_left w v b a (by rw [dot_comm]; exact hOrthogonal) hW hB

/-- Two quarter-square-length orthogonal vectors have a noncancelling
convex blend. Nonnegative coefficients are unnecessary for this square
estimate; only their sum is used. -/
theorem orthogonal_convex_bound {D : ℕ} (v w : Fin D → ℚ) (a b : ℚ)
    (hOrthogonal : dot v w = 0) (hV : 1 / 4 ≤ squareNorm v)
    (hW : 1 / 4 ≤ squareNorm w) (hSum : a + b = 1) :
    1 / 16 ≤ squareNorm (blend a v b w) := by
  by_cases hA : 1 / 2 ≤ a
  · exact orthogonal_large_left v w a b hOrthogonal hV hA
  · have hB : 1 / 2 ≤ b := by linarith
    exact orthogonal_large_right v w a b hOrthogonal hW hB

/-- Radial inward vector in units of the fixed rational shell width. -/
def normalDirection {D : ℕ} (normal : Fin D → ℚ) (h : ℚ) : Fin D → ℚ :=
  scaled (1 / h) normal

/-- The radius parameter is rational squared distance divided by h². -/
def radiusParameter {D : ℕ} (normal : Fin D → ℚ) (h : ℚ) : ℚ := squareNorm normal / h ^ 2

theorem normalDirection_squareNorm {D : ℕ} (normal : Fin D → ℚ) (h : ℚ) :
    squareNorm (normalDirection normal h) = radiusParameter normal h := by
  rw [normalDirection, squareNorm_scaled]
  simp only [radiusParameter, div_pow, one_pow, one_div, div_eq_mul_inv]
  ring

/-- Exact squared-radius shell profile. At squared radii h²,4h²,9h² the
values are respectively normal/h, negative tangent, and default. -/
def profile {D : ℕ} (tangent normal default : Fin D → ℚ) (h : ℚ) : Fin D → ℚ :=
  let q := radiusParameter normal h
  if q ≤ 1 then blend (1 - q) tangent q (normalDirection normal h)
  else if q ≤ 4 then blend ((4 - q) / 3) (normalDirection normal h) ((q - 1) / 3) (scaled (-1) tangent)
  else if q ≤ 9 then blend ((9 - q) / 5) (scaled (-1) tangent) ((q - 4) / 5) default
  else default

/-- Orthogonality to the unscaled normal is preserved by radial scaling. -/
theorem normal_orthogonal {D : ℕ} (tangent normal : Fin D → ℚ) (h : ℚ)
    (hOrthogonal : dot tangent normal = 0) : dot tangent (normalDirection normal h) = 0 := by
  rw [normalDirection, dot_scaled_right, hOrthogonal, mul_zero]

/-- The local three-shell field has uniformly nonzero displacement in
all four regions. Only consecutive pairs of directions need be orthogonal. -/
theorem profile_squareNorm_lower {D : ℕ} (tangent normal default : Fin D → ℚ)
    (h : ℚ) (hPositive : 0 < h)
    (hTangent : 1 / 4 ≤ squareNorm tangent) (hDefault : 1 / 4 ≤ squareNorm default)
    (hNormalOrthogonal : dot tangent normal = 0) (hDefaultOrthogonal : dot tangent default = 0) :
    1 / 16 ≤ squareNorm (profile tangent normal default h) := by
  let q := radiusParameter normal h
  let n := normalDirection normal h
  have hQ : 0 ≤ q := div_nonneg (squareNorm_nonnegative normal) (sq_nonneg h)
  have hN : squareNorm n = q := normalDirection_squareNorm normal h
  have hTN : dot tangent n = 0 := normal_orthogonal tangent normal h hNormalOrthogonal
  have hNT : dot n (scaled (-1) tangent) = 0 := by
    rw [dot_scaled_right, dot_comm n tangent, hTN, mul_zero]
  have hTE : dot (scaled (-1) tangent) default = 0 := by
    rw [dot_scaled_left, hDefaultOrthogonal, mul_zero]
  have hMinus : 1 / 4 ≤ squareNorm (scaled (-1) tangent) := by
    simpa [squareNorm_scaled] using hTangent
  unfold profile
  change 1 / 16 ≤ squareNorm (if q ≤ 1 then _ else if q ≤ 4 then _ else if q ≤ 9 then _ else _)
  split_ifs with hOne hFour hNine
  · by_cases hSmall : q ≤ 1 / 2
    · apply orthogonal_large_left tangent n (1 - q) q hTN hTangent
      linarith
    · apply orthogonal_large_right tangent n (1 - q) q hTN
      · rw [hN]; linarith
      · linarith
  · apply orthogonal_convex_bound n (scaled (-1) tangent)
      ((4 - q) / 3) ((q - 1) / 3) hNT
    · rw [hN]; linarith
    · exact hMinus
    · ring
  · apply orthogonal_convex_bound (scaled (-1) tangent) default
      ((9 - q) / 5) ((q - 4) / 5) hTE hMinus hDefault
    ring
  · exact (by norm_num : (1 : ℚ) / 16 ≤ 1 / 4).trans hDefault

/-- Squared norm of a coordinatewise small rational vector. -/
theorem squareNorm_le_coordinate_bound {D : ℕ} (v : Fin D → ℚ) (ε : ℚ)
    (hε : 0 ≤ ε) (hSmall : ∀ i, |v i| ≤ ε) : squareNorm v ≤ D * ε ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin D, ε ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hAbs := hSmall i
      have hAbsNonnegative := abs_nonneg (v i)
      nlinarith [sq_abs (v i)]
    _ = D * ε ^ 2 := by simp

/-- The actual local profile excludes a coordinatewise approximate zero
at every accuracy whose squared bound is below its uniform displacement. -/
theorem profile_not_approx_zero {D : ℕ} (tangent normal default : Fin D → ℚ)
    (h ε : ℚ) (hPositive : 0 < h) (hε : 0 ≤ ε) (hAccuracy : (D : ℚ) * ε ^ 2 < 1 / 16)
    (hTangent : 1 / 4 ≤ squareNorm tangent) (hDefault : 1 / 4 ≤ squareNorm default)
    (hNormalOrthogonal : dot tangent normal = 0) (hDefaultOrthogonal : dot tangent default = 0) :
    ¬ ∀ i, |profile tangent normal default h i| ≤ ε := by
  intro hSmall
  have hLow := profile_squareNorm_lower tangent normal default h hPositive
    hTangent hDefault hNormalOrthogonal hDefaultOrthogonal
  have hHigh := squareNorm_le_coordinate_bound _ ε hε hSmall
  linarith

end ThreeShellField
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
