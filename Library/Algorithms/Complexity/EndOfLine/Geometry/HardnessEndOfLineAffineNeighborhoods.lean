import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineAffineTubeTests
import Mathlib.Tactic

/-!
# Explicit rational neighborhoods for finite affine predicates

These lemmas express neighborhood statements directly with rational
coordinate error bounds. They do not invoke an unrestricted local to
global theorem over the rationals. The elementary affine estimate supplies
both strict-test stability and exclusion of a closed affine region that
does not contain the query.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace AffineNeighborhoods

open RationalHyperplaneGluing ThreeShellField

/-- Coordinate sup-error neighborhood, with a rational radius. -/
def Near {D : ℕ} (x y : Fin D → ℚ) (η : ℚ) : Prop := ∀ i, |x i - y i| ≤ η

/-- A literal positive-radius rational neighborhood satisfying a predicate. -/
def Stable {D : ℕ} (p : (Fin D → ℚ) → Prop) (x : Fin D → ℚ) : Prop :=
  ∃ η : ℚ, 0 < η ∧ ∀ y, Near x y η → p y

theorem stable_true {D : ℕ} (x : Fin D → ℚ) : Stable (fun _ => True) x :=
  ⟨1, by norm_num, by intros; trivial⟩

theorem Stable.mono {D : ℕ} {p q : (Fin D → ℚ) → Prop} {x : Fin D → ℚ}
    (hp : Stable p x) (hpq : ∀ y, p y → q y) : Stable q x := by
  obtain ⟨η, hη, hp⟩ := hp
  exact ⟨η, hη, fun y hy => hpq y (hp y hy)⟩

theorem Stable.and {D : ℕ} {p q : (Fin D → ℚ) → Prop} {x : Fin D → ℚ}
    (hp : Stable p x) (hq : Stable q x) : Stable (fun y => p y ∧ q y) x := by
  obtain ⟨η, hη, hp⟩ := hp
  obtain ⟨θ, hθ, hq⟩ := hq
  refine ⟨min η θ, lt_min hη hθ, ?_⟩
  intro y hy
  exact ⟨hp y (fun i => (hy i).trans (min_le_left _ _)), hq y (fun i => (hy i).trans (min_le_right _ _))⟩

theorem stable_of_all {D : ℕ} {ι : Type} [Fintype ι]
    (p : ι → (Fin D → ℚ) → Prop) (x : Fin D → ℚ)
    (h : ∀ i, Stable (p i) x) : Stable (fun y => ∀ i, p i y) x := by
  classical
  have hFin : ∀ s : Finset ι, Stable (fun y => ∀ i ∈ s, p i y) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (stable_true x).mono (by simp)
    | @insert a s ha ih =>
        exact ((h a).and ih).mono (by intro y hy; simpa using hy)
  simpa using hFin Finset.univ

/-- The exact coefficient l1 bound of an affine rational cut. -/
def coefficientBound {D : ℕ} (cut : Cut D) : ℚ := ∑ i, |cut.coefficient i|

theorem coefficientBound_nonnegative {D : ℕ} (cut : Cut D) : 0 ≤ coefficientBound cut := by
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem eval_close {D : ℕ} (cut : Cut D) (x y : Fin D → ℚ) (η : ℚ)
    (hNear : Near x y η) : |cut.eval x - cut.eval y| ≤ coefficientBound cut * η := by
  have hEq : cut.eval x - cut.eval y = ∑ i, cut.coefficient i * (x i - y i) := by
    unfold Cut.eval dot
    calc
      _ = (∑ i, cut.coefficient i * x i) - ∑ i, cut.coefficient i * y i := by ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hEq]
  calc
    _ ≤ ∑ i, |cut.coefficient i * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |cut.coefficient i| * η := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hNear i) (abs_nonneg _)
    _ = coefficientBound cut * η := (Finset.sum_mul _ _ _).symm

/-- Every strict affine inequality persists on an explicit rational ball. -/
theorem stable_negative {D : ℕ} (cut : Cut D) (x : Fin D → ℚ)
    (hNegative : cut.eval x < 0) : Stable (fun y => cut.eval y < 0) x := by
  let C := coefficientBound cut
  let η := -cut.eval x / (2 * (C + 1))
  have hC : 0 ≤ C := coefficientBound_nonnegative cut
  have hDen : 0 < 2 * (C + 1) := by linarith
  have hη : 0 < η := div_pos (by linarith) hDen
  refine ⟨η, hη, ?_⟩
  intro y hy
  have hBound := eval_close cut x y η hy
  have hProduct : 2 * (C + 1) * η = -cut.eval x := by
    dsimp [η]
    field_simp
  have hSmall : C * η < -cut.eval x := by nlinarith
  have hLower := neg_abs_le (cut.eval x - cut.eval y)
  change |cut.eval x - cut.eval y| ≤ C * η at hBound
  linarith

theorem stable_positive {D : ℕ} (cut : Cut D) (x : Fin D → ℚ)
    (hPositive : 0 < cut.eval x) : Stable (fun y => 0 < cut.eval y) x := by
  have h := stable_negative (AffineTubeTests.scale (-1) cut) x (by simp; linarith)
  exact h.mono (by intro y hy; simp only [AffineTubeTests.scale_eval] at hy; linarith)

/-- Positive formulas describe finite unions of closed affine polyhedra. -/
inductive ClosedFormula (D : ℕ)
  | truth : ClosedFormula D
  | falsity : ClosedFormula D
  | atom : Cut D → ClosedFormula D
  | conj : ClosedFormula D → ClosedFormula D → ClosedFormula D
  | disj : ClosedFormula D → ClosedFormula D → ClosedFormula D

def ClosedFormula.Holds {D : ℕ} : ClosedFormula D → (Fin D → ℚ) → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .atom cut, x => cut.eval x ≤ 0
  | .conj p q, x => p.Holds x ∧ q.Holds x
  | .disj p q, x => p.Holds x ∨ q.Holds x

def ClosedFormula.atoms {D : ℕ} : ClosedFormula D → List (Cut D)
  | .truth => []
  | .falsity => []
  | .atom cut => [cut]
  | .conj p q => p.atoms ++ q.atoms
  | .disj p q => p.atoms ++ q.atoms

/-- A query outside a closed affine formula has a whole positive-radius
neighborhood outside it. This handles strict complements without ghost
sign-pattern assumptions. -/
theorem ClosedFormula.stable_not {D : ℕ} (formula : ClosedFormula D)
    (x : Fin D → ℚ) (hNot : ¬ formula.Holds x) : Stable (fun y => ¬ formula.Holds y) x := by
  induction formula with
  | truth => exact False.elim (hNot trivial)
  | falsity => exact (stable_true x).mono (by intros; trivial)
  | atom cut =>
      exact (stable_positive cut x (lt_of_not_ge hNot)).mono (by intro y hy; exact not_le_of_gt hy)
  | conj p q hp hq =>
      by_cases hP : p.Holds x
      · have hQ : ¬ q.Holds x := fun h => hNot ⟨hP, h⟩
        exact (hq hQ).mono (by intro y hy h; exact hy h.2)
      · exact (hp hP).mono (by intro y hy h; exact hy h.1)
  | disj p q hp hq =>
      have hP : ¬ p.Holds x := fun h => hNot (Or.inl h)
      have hQ : ¬ q.Holds x := fun h => hNot (Or.inr h)
      exact ((hp hP).and (hq hQ)).mono (by intro y hy h; exact h.elim hy.1 hy.2)

end AffineNeighborhoods
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
