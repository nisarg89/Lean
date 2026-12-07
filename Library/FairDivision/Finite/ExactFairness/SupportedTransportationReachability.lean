import FairDivision.Finite.ExactFairness.SupportedTransportationClosedSet
import Mathlib.Logic.Relation

/-!
# A deficit is reachable from every surplus row

Positive off-diagonal entries of a column-stochastic matrix give the
alternating edges used in the manuscript's row-balancing path. A
reachable set with no deficit would contradict the closed-set mass
bound.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A positive entry of `K` gives a directed transfer arc. -/
def PositiveArc {n : ℕ} (K : Fin n → Fin n → ℝ)
    (i j : Fin n) : Prop := 0 < K i j

/-- Rows reachable from `start` by positive transfer arcs. -/
noncomputable def positiveReachableSet {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter
    (fun j => Relation.ReflTransGen (PositiveArc K) start j)

/-- Every positive transfer arc out of a reachable row stays in the
reachable set. -/
theorem positiveReachableSet_closed {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start : Fin n)
    (i : Fin n) (hi : i ∈ positiveReachableSet K start)
    (j : Fin n) (hij : PositiveArc K i j) :
    j ∈ positiveReachableSet K start := by
  classical
  have hreach : Relation.ReflTransGen (PositiveArc K) start i := by
    simpa [positiveReachableSet] using hi
  have hreach' := hreach.trans (Relation.ReflTransGen.single hij)
  simpa [positiveReachableSet] using hreach'

/-- If a row has more than unit mass, some deficit row is reachable
through positive entries. -/
theorem exists_reachable_deficit_of_surplus {n : ℕ}
    (K : Fin n → Fin n → ℝ) (hK : IsColumnStochastic K)
    (start : Fin n) (hsurplus : 1 < rowMass K start) :
    ∃ sink : Fin n,
      sink ∈ positiveReachableSet K start ∧ rowMass K sink < 1 := by
  classical
  let S := positiveReachableSet K start
  have hstart : start ∈ S := by
    change start ∈ Finset.univ.filter
      (fun j => Relation.ReflTransGen (PositiveArc K) start j)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hclosed : ∀ i ∈ S, ∀ j ∉ S, K i j = 0 := by
    intro i hi j hj
    have hnot : ¬ 0 < K i j := by
      intro hpos
      exact hj (positiveReachableSet_closed K start i hi j hpos)
    exact le_antisymm (le_of_not_gt hnot) (hK.1 i j)
  have hbound := closedSet_rowMass_le_card K hK S hclosed
  by_contra hnone
  have hall : ∀ i ∈ S, (1 : ℝ) ≤ rowMass K i := by
    intro i hi
    exact le_of_not_gt (fun hlt => hnone ⟨i, hi, hlt⟩)
  have hstrict : (S.card : ℝ) < ∑ i ∈ S, rowMass K i := by
    have hsum : (∑ i ∈ S, (1 : ℝ)) <
        ∑ i ∈ S, rowMass K i := by
      apply Finset.sum_lt_sum
      · intro i hi
        exact hall i hi
      · exact ⟨start, hstart, hsurplus⟩
    simpa using hsum
  exact (not_lt_of_ge hbound) hstrict

end FairDivision.Finite
