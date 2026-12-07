import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineThreeShellProfileCoefficients
import Mathlib.Tactic

/-!
# Explicit coordinate and Lipschitz bounds for rational three-shell profiles

All estimates are coordinatewise rational inequalities. The same fixed shell
width h>0 is used at the two query points; tangent, normal and default may all
vary. The global clamp coefficients handle points in different shells, so no
same-branch premise is imposed. The final constant is an explicit polynomial
in the dimension, the input coordinate bound, and the reciprocal shell width.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.ThreeShellBounds

open ThreeShellField
open scoped BigOperators

/-- Absolute-value product difference, with the coefficient bounded by one. -/
theorem coefficient_product_close (a b x y C δ η : ℚ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ha : |a| ≤ 1) (hy : |y| ≤ C)
    (hxy : |x - y| ≤ δ) (hab : |a - b| ≤ η) :
    |a * x - b * y| ≤ δ + C * η := by
  calc
    _ = |a * (x - y) + (a - b) * y| := by congr 1; ring
    _ ≤ |a| * |x - y| + |a - b| * |y| := by
      simpa only [abs_mul] using abs_add_le (a * (x - y)) ((a - b) * y)
    _ ≤ 1 * δ + η * C := add_le_add
      (mul_le_mul ha hxy (abs_nonneg _) (by norm_num))
      (mul_le_mul hab hy (abs_nonneg _) hη)
    _ = δ + C * η := by ring

/-- Input coordinate bounds become B/h on the normalized normal. -/
theorem normalDirection_abs_le {D : ℕ} (normal : Fin D → ℚ) (B h : ℚ)
    (hPositive : 0 < h) (hNormal : ∀ i, |normal i| ≤ B) (i : Fin D) :
    |normalDirection normal h i| ≤ B / h := by
  have h := div_le_div_of_nonneg_right (hNormal i) hPositive.le
  simpa [normalDirection, scaled, abs_mul, abs_of_pos hPositive,
    abs_div, div_eq_mul_inv, mul_comm] using h

theorem normalDirection_close {D : ℕ} (normal normal' : Fin D → ℚ) (h δ : ℚ)
    (hPositive : 0 < h) (hClose : ∀ i, |normal i - normal' i| ≤ δ) (i : Fin D) :
    |normalDirection normal h i - normalDirection normal' h i| ≤ δ / h := by
  have hFactor : normalDirection normal h i - normalDirection normal' h i =
      (normal i - normal' i) / h := by
    simp only [normalDirection, scaled]
    ring
  rw [hFactor, abs_div, abs_of_pos hPositive]
  exact div_le_div_of_nonneg_right (hClose i) hPositive.le

/-- Convex shell interpolation, including the backwards-tangent branches,
never exceeds the largest of the three direction-coordinate bounds. -/
theorem profile_coordinate_bound_of_normalized {D : ℕ}
    (tangent normal default : Fin D → ℚ) (h C : ℚ) (hC : 0 ≤ C)
    (hTangent : ∀ i, |tangent i| ≤ C)
    (hNormal : ∀ i, |normalDirection normal h i| ≤ C)
    (hDefault : ∀ i, |default i| ≤ C) (i : Fin D) :
    |profile tangent normal default h i| ≤ C := by
  let q := radiusParameter normal h
  have hq : 0 ≤ q := div_nonneg (squareNorm_nonnegative normal) (sq_nonneg h)
  have hMass := coefficient_mass q hq
  rw [profile_eq_coefficients]
  calc
    _ ≤ |tangentCoefficient q * tangent i +
          normalCoefficient q * normalDirection normal h i| +
          |defaultCoefficient q * default i| := abs_add_le _ _
    _ ≤ |tangentCoefficient q| * |tangent i| +
          |normalCoefficient q| * |normalDirection normal h i| +
          |defaultCoefficient q| * |default i| := by
      simpa only [abs_mul] using add_le_add
        (abs_add_le (tangentCoefficient q * tangent i)
          (normalCoefficient q * normalDirection normal h i))
        (le_refl |defaultCoefficient q * default i|)
    _ ≤ |tangentCoefficient q| * C + |normalCoefficient q| * C +
          |defaultCoefficient q| * C := by
      apply add_le_add
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (hTangent i) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hNormal i) (abs_nonneg _))
      · exact mul_le_mul_of_nonneg_left (hDefault i) (abs_nonneg _)
    _ = (|tangentCoefficient q| + |normalCoefficient q| + |defaultCoefficient q|) * C := by ring
    _ = C := by rw [hMass, one_mul]

/-- Requested uniform coordinate bound on the original unnormalized inputs. -/
theorem profile_coordinate_bound {D : ℕ}
    (tangent normal default : Fin D → ℚ) (B h : ℚ)
    (hB : 0 ≤ B) (hPositive : 0 < h)
    (hTangent : ∀ i, |tangent i| ≤ B)
    (hNormal : ∀ i, |normal i| ≤ B)
    (hDefault : ∀ i, |default i| ≤ B) (i : Fin D) :
    |profile tangent normal default h i| ≤ max B (B / h) := by
  apply profile_coordinate_bound_of_normalized tangent normal default h (max B (B / h))
    (hB.trans (le_max_left _ _))
  · intro j
    exact (hTangent j).trans (le_max_left _ _)
  · intro j
    exact (normalDirection_abs_le normal B h hPositive hNormal j).trans (le_max_right _ _)
  · intro j
    exact (hDefault j).trans (le_max_left _ _)

/-- A square differs by its two bounded linear factors. -/
theorem coordinate_square_close (a b B δ : ℚ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hab : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ 2 * B * δ := by
  have hSum : |a + b| ≤ 2 * B := (abs_add_le a b).trans (by linarith)
  calc
    _ = |(a - b) * (a + b)| := by congr 1; ring
    _ = |a - b| * |a + b| := abs_mul _ _
    _ ≤ δ * (2 * B) := mul_le_mul hab hSum (abs_nonneg _) hδ
    _ = 2 * B * δ := by ring

/-- The squared norm has explicit sup-coordinate Lipschitz constant 2DB. -/
theorem squareNorm_close {D : ℕ} (normal normal' : Fin D → ℚ) (B δ : ℚ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hNormal : ∀ i, |normal i| ≤ B) (hNormal' : ∀ i, |normal' i| ≤ B)
    (hClose : ∀ i, |normal i - normal' i| ≤ δ) :
    |squareNorm normal - squareNorm normal'| ≤ 2 * (D : ℚ) * B * δ := by
  rw [squareNorm, squareNorm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin D, |normal i ^ 2 - normal' i ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin D, 2 * B * δ := Finset.sum_le_sum
      (fun i _ => coordinate_square_close (normal i) (normal' i) B δ hB hδ
        (hNormal i) (hNormal' i) (hClose i))
    _ = 2 * (D : ℚ) * B * δ := by simp; ring

theorem radiusParameter_close {D : ℕ} (normal normal' : Fin D → ℚ) (B h δ : ℚ)
    (hB : 0 ≤ B) (hPositive : 0 < h) (hδ : 0 ≤ δ)
    (hNormal : ∀ i, |normal i| ≤ B) (hNormal' : ∀ i, |normal' i| ≤ B)
    (hClose : ∀ i, |normal i - normal' i| ≤ δ) :
    |radiusParameter normal h - radiusParameter normal' h| ≤
      (2 * (D : ℚ) * B / h ^ 2) * δ := by
  have hSq : 0 < h ^ 2 := sq_pos_of_pos hPositive
  have hFactor : radiusParameter normal h - radiusParameter normal' h =
      (squareNorm normal - squareNorm normal') / h ^ 2 := by
    unfold radiusParameter
    ring
  rw [hFactor, abs_div, abs_of_pos hSq]
  have h := div_le_div_of_nonneg_right
    (squareNorm_close normal normal' B δ hB hδ hNormal hNormal' hClose) hSq.le
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

/-- Normalized-coordinate form of the global profile estimate. It allows
independent tangent, radial, default and squared-radius error budgets. -/
theorem profile_close_of_normalized {D : ℕ}
    (tangent normal default tangent' normal' default' : Fin D → ℚ)
    (h C δT δN δE η : ℚ) (hC : 0 ≤ C)
    (hδT : 0 ≤ δT) (hδN : 0 ≤ δN) (hδE : 0 ≤ δE) (hη : 0 ≤ η)
    (hTangent' : ∀ i, |tangent' i| ≤ C)
    (hNormal' : ∀ i, |normalDirection normal' h i| ≤ C)
    (hDefault' : ∀ i, |default' i| ≤ C)
    (hTangentClose : ∀ i, |tangent i - tangent' i| ≤ δT)
    (hNormalClose : ∀ i, |normalDirection normal h i - normalDirection normal' h i| ≤ δN)
    (hDefaultClose : ∀ i, |default i - default' i| ≤ δE)
    (hRadiusClose : |radiusParameter normal h - radiusParameter normal' h| ≤ η)
    (i : Fin D) :
    |profile tangent normal default h i - profile tangent' normal' default' h i| ≤
      δT + δN + δE + 5 * C * η := by
  let q := radiusParameter normal h
  let r := radiusParameter normal' h
  have hq : 0 ≤ q := div_nonneg (squareNorm_nonnegative normal) (sq_nonneg h)
  have hBounds := coefficient_bounds q hq
  have hT := coefficient_product_close
    (tangentCoefficient q) (tangentCoefficient r) (tangent i) (tangent' i)
    C δT (2 * η) hC hδT (by positivity) hBounds.1 (hTangent' i) (hTangentClose i)
    ((tangentCoefficient_close q r).trans (by nlinarith [hRadiusClose]))
  have hN := coefficient_product_close
    (normalCoefficient q) (normalCoefficient r)
    (normalDirection normal h i) (normalDirection normal' h i)
    C δN (2 * η) hC hδN (by positivity) hBounds.2.1 (hNormal' i) (hNormalClose i)
    ((normalCoefficient_close q r).trans (by nlinarith [hRadiusClose]))
  have hE := coefficient_product_close
    (defaultCoefficient q) (defaultCoefficient r) (default i) (default' i)
    C δE η hC hδE hη hBounds.2.2 (hDefault' i) (hDefaultClose i)
    ((defaultCoefficient_close q r).trans hRadiusClose)
  rw [profile_eq_coefficients, profile_eq_coefficients]
  have hIdentity :
      (tangentCoefficient q * tangent i + normalCoefficient q * normalDirection normal h i +
        defaultCoefficient q * default i) -
      (tangentCoefficient r * tangent' i + normalCoefficient r * normalDirection normal' h i +
        defaultCoefficient r * default' i) =
      (tangentCoefficient q * tangent i - tangentCoefficient r * tangent' i) +
      (normalCoefficient q * normalDirection normal h i -
        normalCoefficient r * normalDirection normal' h i) +
      (defaultCoefficient q * default i - defaultCoefficient r * default' i) := by ring
  rw [hIdentity]
  have hTriangle := (abs_add_le
    (tangentCoefficient q * tangent i - tangentCoefficient r * tangent' i +
      (normalCoefficient q * normalDirection normal h i - normalCoefficient r * normalDirection normal' h i))
    (defaultCoefficient q * default i - defaultCoefficient r * default' i)).trans
    (add_le_add
      (abs_add_le
        (tangentCoefficient q * tangent i - tangentCoefficient r * tangent' i)
        (normalCoefficient q * normalDirection normal h i -
          normalCoefficient r * normalDirection normal' h i))
      (le_refl |defaultCoefficient q * default i - defaultCoefficient r * default' i|))
  nlinarith

/-- Explicit global coefficient for bounded raw triples. -/
def lipschitzConstant (D : ℕ) (B h : ℚ) : ℚ :=
  2 + 1 / h + 10 * (D : ℚ) * B * max B (B / h) / h ^ 2

/-- Main cross-shell coordinate estimate. Both full triples may vary, and
all three shell boundaries are included without additional hypotheses. -/
theorem profile_close {D : ℕ}
    (tangent normal default tangent' normal' default' : Fin D → ℚ)
    (B h δ : ℚ) (hB : 0 ≤ B) (hPositive : 0 < h) (hδ : 0 ≤ δ)
    (hTangent : ∀ i, |tangent i| ≤ B) (hNormal : ∀ i, |normal i| ≤ B)
    (hDefault : ∀ i, |default i| ≤ B)
    (hTangent' : ∀ i, |tangent' i| ≤ B) (hNormal' : ∀ i, |normal' i| ≤ B)
    (hDefault' : ∀ i, |default' i| ≤ B)
    (hTangentClose : ∀ i, |tangent i - tangent' i| ≤ δ)
    (hNormalClose : ∀ i, |normal i - normal' i| ≤ δ)
    (hDefaultClose : ∀ i, |default i - default' i| ≤ δ)
    (i : Fin D) :
    |profile tangent normal default h i - profile tangent' normal' default' h i| ≤
      lipschitzConstant D B h * δ := by
  let C := max B (B / h)
  let η := (2 * (D : ℚ) * B / h ^ 2) * δ
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hEstimate := profile_close_of_normalized
    tangent normal default tangent' normal' default' h C δ (δ / h) δ η
    hC hδ (div_nonneg hδ hPositive.le) hδ hη
    (fun j => (hTangent' j).trans (le_max_left _ _))
    (fun j => (normalDirection_abs_le normal' B h hPositive hNormal' j).trans (le_max_right _ _))
    (fun j => (hDefault' j).trans (le_max_left _ _))
    hTangentClose (normalDirection_close normal normal' h δ hPositive hNormalClose)
    hDefaultClose (radiusParameter_close normal normal' B h δ hB hPositive hδ
      hNormal hNormal' hNormalClose) i
  have hRight : δ + δ / h + δ + 5 * C * η = lipschitzConstant D B h * δ := by
    dsimp [C, η, lipschitzConstant]
    ring
  simpa only [hRight] using hEstimate

/-- A literal polynomial majorant in D,B and the reciprocal width. -/
def polynomialLipschitzConstant (D : ℕ) (B h : ℚ) : ℚ :=
  2 + 1 / h + 10 * (D : ℚ) * B ^ 2 * (1 + 1 / h) / h ^ 2

theorem lipschitzConstant_le_polynomial (D : ℕ) (B h : ℚ)
    (hB : 0 ≤ B) (hPositive : 0 < h) :
    lipschitzConstant D B h ≤ polynomialLipschitzConstant D B h := by
  have hBh : 0 ≤ B / h := div_nonneg hB hPositive.le
  have hMax : max B (B / h) ≤ B + B / h := max_le (by linarith) (by linarith)
  have hFactor : 0 ≤ 10 * (D : ℚ) * B / h ^ 2 := by positivity
  have hWeighted := mul_le_mul_of_nonneg_left hMax hFactor
  have hLeft : (10 * (D : ℚ) * B / h ^ 2) * max B (B / h) =
      10 * (D : ℚ) * B * max B (B / h) / h ^ 2 := by ring
  have hRight : (10 * (D : ℚ) * B / h ^ 2) * (B + B / h) =
      10 * (D : ℚ) * B ^ 2 * (1 + 1 / h) / h ^ 2 := by ring
  rw [hLeft, hRight] at hWeighted
  unfold lipschitzConstant polynomialLipschitzConstant
  linarith

theorem profile_close_polynomial {D : ℕ}
    (tangent normal default tangent' normal' default' : Fin D → ℚ)
    (B h δ : ℚ) (hB : 0 ≤ B) (hPositive : 0 < h) (hδ : 0 ≤ δ)
    (hTangent : ∀ i, |tangent i| ≤ B) (hNormal : ∀ i, |normal i| ≤ B)
    (hDefault : ∀ i, |default i| ≤ B)
    (hTangent' : ∀ i, |tangent' i| ≤ B) (hNormal' : ∀ i, |normal' i| ≤ B)
    (hDefault' : ∀ i, |default' i| ≤ B)
    (hTangentClose : ∀ i, |tangent i - tangent' i| ≤ δ)
    (hNormalClose : ∀ i, |normal i - normal' i| ≤ δ)
    (hDefaultClose : ∀ i, |default i - default' i| ≤ δ)
    (i : Fin D) :
    |profile tangent normal default h i - profile tangent' normal' default' h i| ≤
      polynomialLipschitzConstant D B h * δ := by
  exact (profile_close tangent normal default tangent' normal' default' B h δ hB hPositive hδ
    hTangent hNormal hDefault hTangent' hNormal' hDefault'
    hTangentClose hNormalClose hDefaultClose i).trans
    (mul_le_mul_of_nonneg_right (lipschitzConstant_le_polynomial D B h hB hPositive) hδ)

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.ThreeShellBounds
