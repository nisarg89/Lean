import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineAffineTubeTests
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineWholePhaseLipschitz
import Mathlib.Tactic

/-!
# Literal finite affine formulas for every static selector predicate

Phase parameters and both corner offsets are affine rational forms. Strict
longitudinal tests are the negations of opposite closed cuts. The complete
in-piece predicate is therefore a finite Boolean formula in actual affine
tests; combining it with the explicit tube conjunction and the constant
retained-edge predicate gives the exact global candidate-membership formula.
This is a proof-only normal form of the unchanged six-query implementation.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace AffinePieceTests

open RationalHyperplaneGluing ThreeShellField

/-- Finite Boolean formulas over literal rational affine comparisons. -/
inductive Formula (D : ℕ)
  | truth : Formula D
  | falsity : Formula D
  | atom : Cut D → Formula D
  | conj : Formula D → Formula D → Formula D
  | disj : Formula D → Formula D → Formula D
  | neg : Formula D → Formula D

/-- Propositional interpretation, with the exact closed-cut convention. -/
def Formula.Holds {D : ℕ} : Formula D → (Fin D → ℚ) → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .atom cut, x => cut.eval x ≤ 0
  | .conj p q, x => p.Holds x ∧ q.Holds x
  | .disj p q, x => p.Holds x ∨ q.Holds x
  | .neg p, x => ¬ p.Holds x

/-- No infinitely indexed predicate is hidden in this formula type. -/
def Formula.atoms {D : ℕ} : Formula D → List (Cut D)
  | .truth => []
  | .falsity => []
  | .atom cut => [cut]
  | .conj p q => p.atoms ++ q.atoms
  | .disj p q => p.atoms ++ q.atoms
  | .neg p => p.atoms

/-- Conditional written with the same finite Boolean operations. -/
def iteFormula {D : ℕ} (p q r : Formula D) : Formula D :=
  .disj (.conj p q) (.conj (.neg p) r)

/-- Finite conjunction of an explicit affine test list. -/
def all {D : ℕ} : List (Cut D) → Formula D
  | [] => .truth
  | cut :: cuts => .conj (.atom cut) (all cuts)

theorem all_holds_iff {D : ℕ} (cuts : List (Cut D)) (x : Fin D → ℚ) :
    (all cuts).Holds x ↔ AffineTubeTests.Satisfies cuts x := by
  induction cuts with
  | nil => simp [all, Formula.Holds, AffineTubeTests.Satisfies]
  | cons cut cuts ih => simp [all, Formula.Holds, AffineTubeTests.Satisfies, ih]

/-- Relative parameter about an arbitrary actual corner vertex. -/
def relativeForm {D : ℕ} (vertex vector : Fin D → ℚ) : Cut D where
  coefficient := fun i => vector i / squareNorm vector
  constant := -dot vector vertex / squareNorm vector

@[simp] theorem relativeForm_eval {D : ℕ} (vertex vector x : Fin D → ℚ) :
    (relativeForm vertex vector).eval x = RationalCornerCut.relativeParameter vertex vector x := by
  have hDot : dot (fun i => vector i / squareNorm vector) x = dot vector x / squareNorm vector := by
    unfold dot
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [relativeForm, Cut.eval, hDot]
  unfold RationalCornerCut.relativeParameter
  rw [OrthogonalProjection.dot_difference_right]
  ring

def incomingForm {D : ℕ} (vertex incoming : Fin D → ℚ) (H : ℚ) : Cut D :=
  AffineTubeTests.sub (relativeForm vertex incoming) (AffineTubeTests.constant (-H))

def outgoingForm {D : ℕ} (vertex outgoing : Fin D → ℚ) (H : ℚ) : Cut D :=
  AffineTubeTests.sub (AffineTubeTests.constant H) (relativeForm vertex outgoing)

@[simp] theorem incomingForm_eval {D : ℕ} (vertex incoming x : Fin D → ℚ) (H : ℚ) :
    (incomingForm vertex incoming H).eval x = RationalCornerCut.incomingOffset vertex incoming x H := by
  simp [incomingForm, RationalCornerCut.incomingOffset]

@[simp] theorem outgoingForm_eval {D : ℕ} (vertex outgoing x : Fin D → ℚ) (H : ℚ) :
    (outgoingForm vertex outgoing H).eval x = RationalCornerCut.outgoingOffset vertex outgoing x H := by
  simp [outgoingForm, RationalCornerCut.outgoingOffset]

/-- Strict start and finish tests expressed by closed affine atoms. -/
def startCondition {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : Formula (3 * N + 1) :=
  .neg (.atom (AffineTubeTests.scale (-1) (WholePhaseLipschitz.parameterCut u v phase H)))

def finishCondition {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : Formula (3 * N + 1) :=
  .neg (.atom (WholePhaseLipschitz.parameterCut u v phase (1 - H)))

@[simp] theorem startCondition_holds {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (H : ℚ)
    (x : Fin (3 * N + 1) → ℚ) :
    (startCondition u v phase H).Holds x ↔ RoutedPhaseField.parameter u v phase x < H := by
  simp only [startCondition, Formula.Holds, AffineTubeTests.scale_eval, WholePhaseLipschitz.parameterCut_eval]
  constructor <;> intro h <;> linarith

@[simp] theorem finishCondition_holds {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (H : ℚ)
    (x : Fin (3 * N + 1) → ℚ) :
    (finishCondition u v phase H).Holds x ↔ 1 - H < RoutedPhaseField.parameter u v phase x := by
  simp only [finishCondition, Formula.Holds, WholePhaseLipschitz.parameterCut_eval]
  constructor <;> intro h <;> linarith

/-- Literal start/finish wedge requirements; neighbor lookup is constant
when evaluating the static route's affine formula. -/
def startRequirement {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : Formula (3 * N + 1) :=
  match PhaseAdjacency.previous P S u v phase with
  | none => .truth
  | some route => .atom (AffineTubeTests.scale (-1)
      (incomingForm (SegmentField.start u v phase) (SegmentField.tangent route.1.1 route.1.2 route.2) H))

def finishRequirement {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : Formula (3 * N + 1) :=
  match PhaseAdjacency.next P S u v phase with
  | none => .truth
  | some route => .atom (AffineTubeTests.scale (-1)
      (outgoingForm (SegmentField.finish u v phase) (SegmentField.tangent route.1.1 route.1.2 route.2) H))

def pieceFormula {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : Formula (3 * N + 1) :=
  iteFormula (startCondition u v phase H) (startRequirement P S u v phase H)
    (iteFormula (finishCondition u v phase H) (finishRequirement P S u v phase H) .truth)

/-- Exact finite affine formula for the actual in-piece predicate. -/
theorem pieceFormula_holds {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) (x : Fin (3 * N + 1) → ℚ) :
    (pieceFormula P S u v phase H).Holds x ↔ FeatureSupport.inPiece P S u v phase x H := by
  have hStart : (startRequirement P S u v phase H).Holds x ↔
      (match PhaseAdjacency.previous P S u v phase with
      | none => True
      | some route => 0 ≤ RationalCornerCut.incomingOffset (SegmentField.start u v phase)
          (SegmentField.tangent route.1.1 route.1.2 route.2) x H) := by
    cases hPrevious : PhaseAdjacency.previous P S u v phase <;>
      simp [startRequirement, hPrevious, Formula.Holds]
  have hFinish : (finishRequirement P S u v phase H).Holds x ↔
      (match PhaseAdjacency.next P S u v phase with
      | none => True
      | some route => 0 ≤ RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
          (SegmentField.tangent route.1.1 route.1.2 route.2) x H) := by
    cases hNext : PhaseAdjacency.next P S u v phase <;>
      simp [finishRequirement, hNext, Formula.Holds]
  by_cases hStartTest : RoutedPhaseField.parameter u v phase x < H
  · simp [pieceFormula, iteFormula, Formula.Holds, startCondition_holds,
      hStartTest, hStart, FeatureSupport.inPiece] <;> rfl
  · by_cases hFinishTest : 1 - H < RoutedPhaseField.parameter u v phase x
    · simp [pieceFormula, iteFormula, Formula.Holds, startCondition_holds, finishCondition_holds,
        hStartTest, hFinishTest, hFinish, FeatureSupport.inPiece] <;> rfl
    · simp [pieceFormula, iteFormula, Formula.Holds, startCondition_holds, finishCondition_holds,
        hStartTest, hFinishTest, FeatureSupport.inPiece]

/-- Exact static route-membership formula; the only nonaffine objects
are constant source-pointer values attached to the fixed route. -/
noncomputable def routeFormula {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (route : FiniteLocalRoutes.Route N) (H h : ℚ) : Formula (3 * N + 1) := by
  classical
  exact .conj (if IsEdge E.predecessor E.successor route.1.1 route.1.2 then .truth else .falsity)
    (.conj (all (AffineTubeTests.tests route.1.1 route.1.2 route.2 (FeatureSupport.radius H h)))
      (pieceFormula E.predecessor E.successor route.1.1 route.1.2 route.2 H))

/-- The actual static model's membership is given by a finite Boolean
formula in literal rational affine tests, with no field-value comparisons. -/
theorem routeFormula_holds {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (route : FiniteLocalRoutes.Route N) (H h : ℚ) (x : Fin (3 * N + 1) → ℚ) :
    (routeFormula E route H h).Holds x ↔ route ∈ AffineSelectorModel.globalValid E x H h := by
  classical
  by_cases hEdge : IsEdge E.predecessor E.successor route.1.1 route.1.2 <;>
    simp [routeFormula, Formula.Holds, all_holds_iff, AffineTubeTests.satisfies_tests_iff,
      pieceFormula_holds, AffineSelectorModel.globalValid, hEdge]

end AffinePieceTests
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
