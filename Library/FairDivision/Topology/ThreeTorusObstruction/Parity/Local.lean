import FairDivision.Topology.ThreeTorusObstruction.Parity.Model

/-! Local parity identities for the six signed axes. -/

set_option autoImplicit false

namespace FairDivision.Topology.ThreeTorusObstruction.Parity

open Label

def onTriangle (f : TriangleCochain) (r : Label → Label) : TriangleCochain :=
  fun a b c => f (r a) (r b) (r c)

def onEdge (f : EdgeCochain) (r : Label → Label) : EdgeCochain := fun a b => f (r a) (r b)

def addTriangles (f g : TriangleCochain) : TriangleCochain := fun a b c => f a b c + g a b c

def localCube (f : TriangleCochain) (a b c d e g h q : Label) : Bit :=
  square f a c e g + square f b d h q +
  square f a b e h + square f c d g q +
  square f a b c d + square f e h g q

def leftPair : EdgeCochain := edgeIndicator parentPos rightPos
def rightPair : EdgeCochain := edgeIndicator parentPos leftPos
def parentPair : EdgeCochain := edgeIndicator leftPos rightPos

@[simp] theorem bit_add_self (b : Bit) : b + b = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

set_option maxHeartbeats 0 in
-- Kernel evaluation checks the complete finite table of signed axes.
set_option maxRecDepth 8000 in
theorem tetraBoundary_eq_zero (a b c d : Label)
    (h : List.Pairwise Compatible [a, b, c, d]) : tetraBoundary positiveTriangle a b c d = 0 := by
  have checked : ∀ a b c d : Label, List.Pairwise Compatible [a, b, c, d] →
      tetraBoundary positiveTriangle a b c d = 0 := by decide
  exact checked a b c d h

/-- On the cube the six internal triangles occur twice in the six tetrahedra. -/
theorem localCube_eq_zero (a b c d e g h q : Label)
    (hcompat : List.Pairwise Compatible [a, b, c, d, e, g, h, q]) :
    localCube positiveTriangle a b c d e g h q = 0 := by
  let τ := positiveTriangle
  let tet := tetraBoundary τ
  have hh : tet a b d q + tet a b h q + tet a c d q + tet a c g q +
      tet a e h q + tet a e g q = localCube τ a b c d e g h q := by
    calc
      _ = localCube τ a b c d e g h q +
            (τ a b q + τ a b q) + (τ a d q + τ a d q) + (τ a h q + τ a h q) +
            (τ a c q + τ a c q) + (τ a g q + τ a g q) + (τ a e q + τ a e q) := by
          dsimp [tet, tetraBoundary, localCube, square]
          ac_rfl
      _ = _ := by simp
  rw [← hh]
  simp only [tet]
  have h₁ : List.Pairwise Compatible [a, b, d, q] := hcompat.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | rfl)
  have h₂ : List.Pairwise Compatible [a, b, h, q] := hcompat.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | rfl)
  have h₃ : List.Pairwise Compatible [a, c, d, q] := hcompat.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | rfl)
  have h₄ : List.Pairwise Compatible [a, c, g, q] := hcompat.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | rfl)
  have h₅ : List.Pairwise Compatible [a, e, h, q] := hcompat.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | rfl)
  have h₆ : List.Pairwise Compatible [a, e, g, q] := hcompat.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | rfl)
  rw [tetraBoundary_eq_zero a b d q h₁, tetraBoundary_eq_zero a b h q h₂,
    tetraBoundary_eq_zero a c d q h₃, tetraBoundary_eq_zero a c g q h₄,
    tetraBoundary_eq_zero a e h q h₅, tetraBoundary_eq_zero a e g q h₆]
  rfl

set_option maxHeartbeats 0 in
-- Kernel evaluation checks the complete finite table of signed axes.
set_option maxRecDepth 8000 in
theorem pairedFaces (a b c : Label)
    (hab : Compatible a b) (hac : Compatible a c) (hbc : Compatible b c) :
    positiveTriangle a b c + onTriangle positiveTriangle flipLeft a b c =
      edgeCoboundary leftPair a b c ∧
    positiveTriangle a b c + onTriangle positiveTriangle flipRight a b c =
      edgeCoboundary rightPair a b c ∧
    positiveTriangle a b c + onTriangle positiveTriangle swapParent a b c =
      edgeCoboundary parentPair a b c := by
  have checked : ∀ a b c : Label, Compatible a b → Compatible a c → Compatible b c →
      positiveTriangle a b c + onTriangle positiveTriangle flipLeft a b c =
        edgeCoboundary leftPair a b c ∧
      positiveTriangle a b c + onTriangle positiveTriangle flipRight a b c =
        edgeCoboundary rightPair a b c ∧
      positiveTriangle a b c + onTriangle positiveTriangle swapParent a b c =
        edgeCoboundary parentPair a b c := by decide
  exact checked a b c hab hac hbc

set_option maxHeartbeats 0 in
-- Kernel evaluation checks the complete finite table of signed axes.
theorem pairedEdges (a b : Label) (hab : Compatible a b) :
    leftPair a b + onEdge leftPair flipRight a b +
      rightPair a b + onEdge rightPair flipLeft a b =
      pointCoboundary (pointIndicator parentPos) a b ∧
    parentPair a b + onEdge parentPair flipLeft a b +
      leftPair a b + onEdge rightPair swapParent a b =
      pointCoboundary (pointIndicator rightPos) a b ∧
    parentPair a b + onEdge parentPair flipRight a b +
      rightPair a b + onEdge leftPair swapParent a b =
      pointCoboundary (pointIndicator leftPos) a b := by
  have checked : ∀ a b : Label, Compatible a b →
      leftPair a b + onEdge leftPair flipRight a b +
        rightPair a b + onEdge rightPair flipLeft a b =
        pointCoboundary (pointIndicator parentPos) a b ∧
      parentPair a b + onEdge parentPair flipLeft a b +
        leftPair a b + onEdge rightPair swapParent a b =
        pointCoboundary (pointIndicator rightPos) a b ∧
      parentPair a b + onEdge parentPair flipRight a b +
        rightPair a b + onEdge leftPair swapParent a b =
        pointCoboundary (pointIndicator leftPos) a b := by decide
  exact checked a b hab

theorem pairedVertices (a : Label) :
    (pointIndicator parentPos a + pointIndicator parentPos (swapParent a)) +
    (pointIndicator rightPos a + pointIndicator rightPos (flipRight a)) +
    (pointIndicator leftPos a + pointIndicator leftPos (flipLeft a)) = 1 := by
  cases a <;> decide

end FairDivision.Topology.ThreeTorusObstruction.Parity
