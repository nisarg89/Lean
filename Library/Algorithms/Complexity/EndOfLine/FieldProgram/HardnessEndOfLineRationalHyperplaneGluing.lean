import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineThreeShellField
import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerDisplacement
import Mathlib.Tactic

/-!
# Rational quantitative gluing across an affine cut hyperplane

A segment between rational queries meets an affine rational cut at a
rational point. Distances from the two endpoints split with coefficients
a and 1−a, so two compatible K-Lipschitz pieces retain the same constant,
without a factor depending on dimension or the number of cuts. This is
the exact primitive for the phase/corner and lower/upper switch planes.
An online search of the official Mathlib Lipschitz interfaces found no
direct rational-coordinate counterpart of this statement.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalHyperplaneGluing

/-- A literal affine cut with rational coefficients and rational constant. -/
structure Cut (D : ℕ) where
  coefficient : Fin D → ℚ
  constant : ℚ

def Cut.eval {D : ℕ} (cut : Cut D) (x : Fin D → ℚ) : ℚ :=
  ThreeShellField.dot cut.coefficient x + cut.constant

/-- The ordinary rational segment point. -/
def point {D : ℕ} (x y : Fin D → ℚ) (a : ℚ) : Fin D → ℚ := fun i => (1 - a) * x i + a * y i

theorem eval_point {D : ℕ} (cut : Cut D) (x y : Fin D → ℚ) (a : ℚ) :
    cut.eval (point x y a) = (1 - a) * cut.eval x + a * cut.eval y := by
  unfold Cut.eval ThreeShellField.dot point
  calc
    (∑ i, cut.coefficient i * ((1 - a) * x i + a * y i)) + cut.constant =
        (∑ i, ((1 - a) * (cut.coefficient i * x i) + a * (cut.coefficient i * y i))) + cut.constant := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-- A separating affine cut has an explicit rational crossing parameter. -/
def crossing {D : ℕ} (cut : Cut D) (x y : Fin D → ℚ) : ℚ :=
  -cut.eval x / (cut.eval y - cut.eval x)

theorem crossing_bounds {D : ℕ} (cut : Cut D) (x y : Fin D → ℚ)
    (hx : cut.eval x ≤ 0) (hy : 0 < cut.eval y) :
    0 ≤ crossing cut x y ∧ crossing cut x y ≤ 1 := by
  have hDen : 0 < cut.eval y - cut.eval x := by linarith
  constructor
  · exact div_nonneg (by linarith) hDen.le
  · apply (div_le_iff₀ hDen).mpr
    change -cut.eval x ≤ 1 * (cut.eval y - cut.eval x)
    linarith

theorem crossing_on_cut {D : ℕ} (cut : Cut D) (x y : Fin D → ℚ)
    (hx : cut.eval x ≤ 0) (hy : 0 < cut.eval y) :
    cut.eval (point x y (crossing cut x y)) = 0 := by
  have hDen : cut.eval y - cut.eval x ≠ 0 := by linarith
  rw [eval_point]
  unfold crossing
  field_simp [hDen]
  ring

/-- Each coordinate error to the crossing point is the corresponding
segment fraction of the original sup-coordinate error. -/
theorem point_errors {D : ℕ} (x y : Fin D → ℚ) (a δ : ℚ) (ha : 0 ≤ a) (haOne : a ≤ 1)
    (hClose : ∀ i, |x i - y i| ≤ δ) :
    (∀ i, |x i - point x y a i| ≤ a * δ) ∧
      (∀ i, |point x y a i - y i| ≤ (1 - a) * δ) := by
  constructor
  · intro i
    have hIdentity : x i - point x y a i = a * (x i - y i) := by dsimp [point]; ring
    rw [hIdentity, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hClose i) ha
  · intro i
    have hIdentity : point x y a i - y i = (1 - a) * (x i - y i) := by dsimp [point]; ring
    rw [hIdentity, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (hClose i) (by linarith)

theorem point_in_cube {D : ℕ} (x y : Fin D → ℚ)
    (hx : StrongSpernerDisplacement.InUnitCube x) (hy : StrongSpernerDisplacement.InUnitCube y)
    (a : ℚ) (ha : 0 ≤ a) (haOne : a ≤ 1) : StrongSpernerDisplacement.InUnitCube (point x y a) := by
  intro i
  dsimp [point]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) (hx i).1) (mul_nonneg ha (hy i).1)
  · have hLeft := mul_le_mul_of_nonneg_left (hx i).2 (by linarith : 0 ≤ 1 - a)
    have hRight := mul_le_mul_of_nonneg_left (hy i).2 ha
    linarith

/-- Compatible rational pieces preserve their common bound on any domain
closed under rational segments, including prefix cells of an affine
decision tree. No compactness or local-to-global theorem over ℚ is used. -/
theorem piecewise_close_on {D : ℕ} (cut : Cut D)
    (left right : (Fin D → ℚ) → Fin D → ℚ) (K : ℚ)
    (domain : (Fin D → ℚ) → Prop)
    (hDomain : ∀ a b, domain a → domain b → ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t))
    (hLeft : ∀ x y, domain x → domain y →
      cut.eval x ≤ 0 → cut.eval y ≤ 0 → ∀ δ, 0 ≤ δ → (∀ i, |x i - y i| ≤ δ) →
      ∀ i, |left x i - left y i| ≤ K * δ)
    (hRight : ∀ x y, domain x → domain y →
      0 ≤ cut.eval x → 0 ≤ cut.eval y → ∀ δ, 0 ≤ δ → (∀ i, |x i - y i| ≤ δ) →
      ∀ i, |right x i - right y i| ≤ K * δ)
    (hInterface : ∀ x, domain x → cut.eval x = 0 → left x = right x)
    (x y : Fin D → ℚ) (hx : domain x) (hy : domain y)
    (δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin D) :
    |(if cut.eval x ≤ 0 then left x i else right x i) -
      (if cut.eval y ≤ 0 then left y i else right y i)| ≤ K * δ := by
  have hCross : ∀ a b, domain a → domain b →
      cut.eval a ≤ 0 → 0 < cut.eval b → (∀ j, |a j - b j| ≤ δ) →
      |left a i - right b i| ≤ K * δ := by
    intro a b ha hb hca hcb hab
    let t := crossing cut a b
    let z := point a b t
    have ht := crossing_bounds cut a b hca hcb
    have hz := hDomain a b ha hb t ht.1 ht.2
    have hPlane := crossing_on_cut cut a b hca hcb
    have hDistances := point_errors a b t δ ht.1 ht.2 hab
    have hL := hLeft a z ha hz hca hPlane.le (t * δ) (mul_nonneg ht.1 hδ) hDistances.1 i
    have hR := hRight z b hz hb hPlane.ge hcb.le ((1 - t) * δ) (mul_nonneg (by linarith [ht.2]) hδ) hDistances.2 i
    have hMatch : left z i = right z i := congrFun (hInterface z hz hPlane) i
    have hIdentity : left a i - right b i = (left a i - left z i) + (right z i - right b i) := by rw [← hMatch]; ring
    rw [hIdentity]
    have hTriangle := (abs_add_le _ _).trans (add_le_add hL hR)
    have hRightEq : K * (t * δ) + K * ((1 - t) * δ) = K * δ := by ring
    exact hTriangle.trans_eq hRightEq
  by_cases hX : cut.eval x ≤ 0
  · by_cases hY : cut.eval y ≤ 0
    · rw [if_pos hX, if_pos hY]
      exact hLeft x y hx hy hX hY δ hδ hClose i
    · rw [if_pos hX, if_neg hY]
      exact hCross x y hx hy hX (lt_of_not_ge hY) hClose
  · by_cases hY : cut.eval y ≤ 0
    · rw [if_neg hX, if_pos hY, abs_sub_comm]
      apply hCross y x hy hx hY (lt_of_not_ge hX)
      intro j
      simpa only [abs_sub_comm] using hClose j
    · rw [if_neg hX, if_neg hY]
      exact hRight x y hx hy (le_of_lt (lt_of_not_ge hX)) (le_of_lt (lt_of_not_ge hY)) δ hδ hClose i


/-- Compatible rational pieces glued across one affine plane preserve
an explicit coordinate Lipschitz constant on the whole cube. The
hypotheses are the actual two branch estimates and their exact interface
identity; there is no compactness or local-to-global step over ℚ. -/
theorem piecewise_close {D : ℕ} (cut : Cut D)
    (left right : (Fin D → ℚ) → Fin D → ℚ) (K : ℚ)
    (hLeft : ∀ x y, StrongSpernerDisplacement.InUnitCube x → StrongSpernerDisplacement.InUnitCube y →
      cut.eval x ≤ 0 → cut.eval y ≤ 0 → ∀ δ, 0 ≤ δ → (∀ i, |x i - y i| ≤ δ) →
      ∀ i, |left x i - left y i| ≤ K * δ)
    (hRight : ∀ x y, StrongSpernerDisplacement.InUnitCube x → StrongSpernerDisplacement.InUnitCube y →
      0 ≤ cut.eval x → 0 ≤ cut.eval y → ∀ δ, 0 ≤ δ → (∀ i, |x i - y i| ≤ δ) →
      ∀ i, |right x i - right y i| ≤ K * δ)
    (hInterface : ∀ x, StrongSpernerDisplacement.InUnitCube x → cut.eval x = 0 → left x = right x)
    (x y : Fin D → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x) (hy : StrongSpernerDisplacement.InUnitCube y)
    (δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin D) :
    |(if cut.eval x ≤ 0 then left x i else right x i) -
      (if cut.eval y ≤ 0 then left y i else right y i)| ≤ K * δ := by
  exact piecewise_close_on cut left right K StrongSpernerDisplacement.InUnitCube
    (fun a b ha hb t ht0 ht1 => point_in_cube a b ha hb t ht0 ht1)
    hLeft hRight hInterface x y hx hy δ hδ hClose i

end RationalHyperplaneGluing
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
