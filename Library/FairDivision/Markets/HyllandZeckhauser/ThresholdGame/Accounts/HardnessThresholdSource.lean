import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# The threshold-game source for FE Section 4 hardness

Panageas--Shein--Taherijam--Vazirani build their matching market from a
finite directed threshold graph. This module defines that typed source and
its exact answer condition. It makes no PPAD-hardness claim. A later word
codec must connect it to `GameTheory.Complexity.Backend.endOfLineRelation` via
`SearchReduction` and must prove machine running-time bounds.

The graph may have self-loops. Its in-neighborhood is a set, so the eventual
word codec must reject or canonicalize repeated directed edges rather than
silently counting multiplicity.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A finite directed graph whose vertices are numbered `0,...,n-1`. -/
structure ThresholdGraph (n : ℕ) where
  edge : Fin n → Fin n → Bool

namespace ThresholdGraph

variable {n : ℕ} (G : ThresholdGraph n)

/-- Vertices with an edge into `v`. -/
def inNeighbors (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G.edge u v = true)

/-- Vertices reached by an edge out of `v`. -/
def outNeighbors (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => G.edge v w = true)

/-- The degree promise required by the market construction. -/
def IsAdmissible : Prop :=
  0 < n ∧
  (∀ v : Fin n, (G.inNeighbors v).card ≤ 2) ∧
  (∀ v : Fin n, 1 ≤ (G.outNeighbors v).card ∧
    (G.outNeighbors v).card ≤ 2)

/-- The approximate threshold-game answer relation from the source paper.
The boundary cases of the threshold band impose no implication. -/
def IsThresholdSolution (κ : ℝ) (z : Fin n → ℝ) : Prop :=
  (∀ v, 0 ≤ z v ∧ z v ≤ 1) ∧
  ∀ v : Fin n,
    ((1 / 2 : ℝ) + κ < ∑ u ∈ G.inNeighbors v, z u → z v ≤ κ) ∧
    (∑ u ∈ G.inNeighbors v, z u < (1 / 2 : ℝ) - κ → 1 - κ ≤ z v)

/-- The rational-output specialization needed for a Boolean search relation.
Rational answers embed into the real statement without changing the graph. -/
def IsRationalThresholdSolution (κ : ℚ) (z : Fin n → ℚ) : Prop :=
  G.IsThresholdSolution (κ : ℝ) (fun v => (z v : ℝ))

end ThresholdGraph

/-- The paper fixes this tolerance, strictly below the source-hardness
threshold `1/6`. -/
def thresholdTolerance : ℚ := 1 / 200

end FairDivision.FE.Hardness
