import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordArray
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Degrees computed directly from the dense FE source edge array

The descriptor producer needs only incoming and outgoing degrees and the
ordered outgoing-neighbor ranks. These identities replace abstract
finite-set cardinalities by sums of zero/one words at explicit row-major
positions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM

/-- Outdegree from a dense numeric edge array. -/
def numericOutDegree (n : ℕ) (edges : List ℕ) (u : Fin n) : ℕ :=
  ∑ v : Fin n, edges.getD (finProdFinEquiv (u, v)).val 0

/-- Indegree from a dense numeric edge array. -/
def numericInDegree (n : ℕ) (edges : List ℕ) (v : Fin n) : ℕ :=
  ∑ u : Fin n, edges.getD (finProdFinEquiv (u, v)).val 0

theorem outNeighborCard_eq_bitSum {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n) :
    (G.outNeighbors u).card =
      ∑ v : Fin n, bitWord (G.edge u v) := by
  classical
  simp [ThresholdGraph.outNeighbors, bitWord, Finset.sum_boole]

theorem inNeighborCard_eq_bitSum {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) :
    (G.inNeighbors v).card =
      ∑ u : Fin n, bitWord (G.edge u v) := by
  classical
  simp [ThresholdGraph.inNeighbors, bitWord, Finset.sum_boole]

/-- The array outdegree scan is extensionally the paper's out-neighbor
cardinality on canonical edge words. -/
theorem numericOutDegree_graphEdgeWords {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n) :
    numericOutDegree n (graphEdgeWords G) u =
      (G.outNeighbors u).card := by
  rw [outNeighborCard_eq_bitSum]
  unfold numericOutDegree
  apply Finset.sum_congr rfl
  intro v _
  have hidx : (finProdFinEquiv (u, v)).val <
      (graphEdgeWords G).length := by
    simpa [graphEdgeWords_length] using
      (finProdFinEquiv (u, v)).isLt
  rw [List.getD_eq_getElem _ _ hidx,
    graphEdgeWords_at]

theorem numericInDegree_graphEdgeWords {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) :
    numericInDegree n (graphEdgeWords G) v =
      (G.inNeighbors v).card := by
  rw [inNeighborCard_eq_bitSum]
  unfold numericInDegree
  apply Finset.sum_congr rfl
  intro u _
  have hidx : (finProdFinEquiv (u, v)).val <
      (graphEdgeWords G).length := by
    simpa [graphEdgeWords_length] using
      (finProdFinEquiv (u, v)).isLt
  rw [List.getD_eq_getElem _ _ hidx,
    graphEdgeWords_at]

def numericOutDegreeWords (n : ℕ) (edges : List ℕ) : List ℕ :=
  List.ofFn (numericOutDegree n edges)

def numericInDegreeWords (n : ℕ) (edges : List ℕ) : List ℕ :=
  List.ofFn (numericInDegree n edges)

theorem numericDegreeWords_lengths (n : ℕ) (edges : List ℕ) :
    (numericOutDegreeWords n edges).length = n ∧
      (numericInDegreeWords n edges).length = n := by
  simp [numericOutDegreeWords, numericInDegreeWords]

/-- Degree promises become machine-word bounds on canonical arrays. -/
theorem numericDegreeWords_admissible {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    (∀ u : Fin n, numericOutDegree n (graphEdgeWords G) u ≤ 2) ∧
    (∀ v : Fin n, numericInDegree n (graphEdgeWords G) v ≤ 2) := by
  rcases hG with ⟨_, hin, hout⟩
  exact ⟨fun u => by
      rw [numericOutDegree_graphEdgeWords]
      exact (hout u).2,
    fun v => by
      rw [numericInDegree_graphEdgeWords]
      exact hin v⟩

end FairDivision.FE.Hardness
