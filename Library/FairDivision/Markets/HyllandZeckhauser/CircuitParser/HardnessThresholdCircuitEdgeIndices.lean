import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeList
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordArray
import Mathlib.Tactic

/-!
# Row-major cell indices of the circuit gadget's sparse edges

A fixed edge-marker can write a `1` at each listed row-major index in
a zeroed dense array. The membership theorem is the exact semantic
bridge to the source threshold graph; repeated edges are harmless.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Row-major flat indices of all gate edges. -/
def thresholdCircuitEdgeIndexList {n m : ℕ}
    (C : PureCircuit n m) : List ℕ :=
  (thresholdCircuitEdgeList C).map
    (fun e => (finProdFinEquiv e).val)

theorem thresholdCircuitEdgeIndexList_length_le
    {n m : ℕ} (C : PureCircuit n m) :
    (thresholdCircuitEdgeIndexList C).length ≤ 7 * m := by
  simpa [thresholdCircuitEdgeIndexList] using
    thresholdCircuitEdgeList_length_le C

theorem thresholdCircuitEdgeIndexList_bound
    {n m : ℕ} (C : PureCircuit n m) :
    ∀ k ∈ thresholdCircuitEdgeIndexList C,
      k < (n + m * 4) * (n + m * 4) := by
  intro k hk
  obtain ⟨e, _, rfl⟩ :=
    List.mem_map.mp
      (by simpa only [thresholdCircuitEdgeIndexList] using hk)
  exact (finProdFinEquiv e).isLt

theorem thresholdCircuitEdgeIndexList_mem_iff
    {n m : ℕ} (C : PureCircuit n m)
    (i j : Fin (n + m * 4)) :
    (finProdFinEquiv (i, j)).val ∈
      thresholdCircuitEdgeIndexList C ↔
        (thresholdGraphOfPureCircuit C).edge i j = true := by
  constructor
  · intro hk
    obtain ⟨e, he, hindex⟩ :=
      List.mem_map.mp
        (by simpa only [thresholdCircuitEdgeIndexList] using hk)
    have heqFin : finProdFinEquiv e =
        finProdFinEquiv (i, j) := Fin.ext hindex
    have heq : e = (i, j) :=
      finProdFinEquiv.injective heqFin
    subst e
    exact (thresholdCircuitEdgeList_mem_iff C i j).mp he
  · intro hedge
    apply List.mem_map.mpr
    exact ⟨(i, j),
      (thresholdCircuitEdgeList_mem_iff C i j).mpr hedge,
      rfl⟩

theorem thresholdCircuitEdgeIndexList_mem_iff_word_one
    {n m : ℕ} (C : PureCircuit n m)
    (i j : Fin (n + m * 4)) :
    (finProdFinEquiv (i, j)).val ∈
      thresholdCircuitEdgeIndexList C ↔
    (graphEdgeWords (thresholdGraphOfPureCircuit C))[(finProdFinEquiv (i, j)).val]'(by
        simpa [graphEdgeWords_length] using
          (finProdFinEquiv (i, j)).isLt) = 1 := by
  rw [thresholdCircuitEdgeIndexList_mem_iff C i j,
    graphEdgeWords_at]
  simpa using
    (bitWord_eq_one
      ((thresholdGraphOfPureCircuit C).edge i j)).symm

end FairDivision.FE.Hardness
