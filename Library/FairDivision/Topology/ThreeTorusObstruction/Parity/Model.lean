import Mathlib.Data.ZMod.Basic

/-! Signed axes and cubical cochains for the torus obstruction. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Topology.ThreeTorusObstruction.Parity

/-- The target cross-polytope has two signed vertices on each of three axes. -/
inductive Label
  | parentPos | parentNeg | leftPos | leftNeg | rightPos | rightNeg
  deriving DecidableEq

open Label

instance : Fintype Label where
  elems := {parentPos, parentNeg, leftPos, leftNeg, rightPos, rightNeg}
  complete x := by cases x <;> decide

def axis : Label → Fin 3
  | parentPos | parentNeg => 0
  | leftPos | leftNeg => 1
  | rightPos | rightNeg => 2

def flipLeft : Label → Label
  | leftPos => leftNeg
  | leftNeg => leftPos
  | a => a

def flipRight : Label → Label
  | rightPos => rightNeg
  | rightNeg => rightPos
  | a => a

def swapParent : Label → Label
  | parentPos => parentNeg
  | parentNeg => parentPos
  | leftPos => rightPos
  | leftNeg => rightNeg
  | rightPos => leftPos
  | rightNeg => leftNeg

def Compatible (a b : Label) : Prop := axis a ≠ axis b ∨ a = b

instance (a b : Label) : Decidable (Compatible a b) :=
  inferInstanceAs (Decidable (axis a ≠ axis b ∨ a = b))

abbrev Bit := ZMod 2
abbrev PointCochain := Label → Bit
abbrev EdgeCochain := Label → Label → Bit
abbrev TriangleCochain := Label → Label → Label → Bit
abbrev Grid := ℕ → ℕ → ℕ → Label

def pointIndicator (a p : Label) : Bit := if p = a then 1 else 0

def edgeIndicator (a b p q : Label) : Bit :=
  if (p = a ∧ q = b) ∨ (p = b ∧ q = a) then 1 else 0

def triangleIndicator (a b c p q r : Label) : Bit :=
  if (p = a ∧ ((q = b ∧ r = c) ∨ (q = c ∧ r = b))) ∨
    (p = b ∧ ((q = a ∧ r = c) ∨ (q = c ∧ r = a))) ∨
    (p = c ∧ ((q = a ∧ r = b) ∨ (q = b ∧ r = a))) then 1 else 0

def positiveTriangle : TriangleCochain := triangleIndicator parentPos leftPos rightPos

def pointCoboundary (f : PointCochain) (p q : Label) : Bit := f p + f q

def edgeCoboundary (f : EdgeCochain) (p q r : Label) : Bit := f p q + f p r + f q r

def tetraBoundary (f : TriangleCochain) (p q r s : Label) : Bit :=
  f p q r + f p q s + f p r s + f q r s

/-- The diagonal always joins the low and high corners of a square. -/
def square (f : TriangleCochain) (p00 p10 p01 p11 : Label) : Bit :=
  f p00 p10 p11 + f p00 p01 p11

def segmentCount (N : ℕ) (f : EdgeCochain) (g : ℕ → Label) : Bit :=
  ∑ i ∈ Finset.range N, f (g i) (g (i + 1))

def squareCount (N : ℕ) (f : TriangleCochain) (g : ℕ → ℕ → Label) : Bit :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    square f (g i j) (g (i + 1) j) (g i (j + 1)) (g (i + 1) (j + 1))

def cubeBoundaryCount (N : ℕ) (f : TriangleCochain) (g : Grid) : Bit :=
  squareCount N f (fun j k => g 0 j k) + squareCount N f (fun j k => g N j k) +
  squareCount N f (fun i k => g i 0 k) + squareCount N f (fun i k => g i N k) +
  squareCount N f (fun i j => g i j 0) + squareCount N f (fun i j => g i j N)

def BoundaryMatching (N : ℕ) (g : Grid) : Prop :=
  (∀ j ≤ N, ∀ k ≤ N, g N j k = flipLeft (g 0 j k)) ∧
  (∀ i ≤ N, ∀ k ≤ N, g i N k = flipRight (g i 0 k)) ∧
  (∀ i ≤ N, ∀ j ≤ N, g i j N = swapParent (g j i 0))

def CellCompatible (N : ℕ) (g : Grid) : Prop :=
  ∀ i < N, ∀ j < N, ∀ k < N, ∀ (a b c d e f : Fin 2),
    Compatible (g (i + a) (j + b) (k + c)) (g (i + d) (j + e) (k + f))

end FairDivision.Topology.ThreeTorusObstruction.Parity
