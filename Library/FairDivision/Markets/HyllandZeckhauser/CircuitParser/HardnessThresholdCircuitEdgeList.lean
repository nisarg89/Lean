import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetGraph
import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Tactic

/-!
# Sparse edge list of the manuscript's four-slot circuit gadget

Each source gate contributes five, six, or seven directed edges. The
ordered list here retains the gate order and the edge order within each
gadget. Its membership is exactly the dense graph used by the semantic
reduction, and its length is at most seven times the gate count. This is
the semantic target for a future costed gate-record parser and edge
marker.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Four harmless filler-cycle edges for a non-PURIFY gate. -/
def thresholdUnusedCycleList {n m : ℕ} (g : Fin m) :
    List (ThresholdGadgetVertex n m ×
      ThresholdGadgetVertex n m) :=
  [(thresholdAux g 0, thresholdAux g 1),
   (thresholdAux g 1, thresholdAux g 2),
   (thresholdAux g 2, thresholdAux g 3),
   (thresholdAux g 3, thresholdAux g 0)]

/-- The same gate edges as `thresholdGateEdges`, with a deterministic
serialization order and no set enumeration. -/
def thresholdGateEdgeList {n m : ℕ} (g : Fin m) :
    PureGate n → List (ThresholdGadgetVertex n m ×
      ThresholdGadgetVertex n m)
  | .neg u v =>
      (thresholdOriginal u, thresholdOriginal v) ::
        thresholdUnusedCycleList g
  | .nor u v w =>
      (thresholdOriginal u, thresholdOriginal w) ::
        (thresholdOriginal v, thresholdOriginal w) ::
          thresholdUnusedCycleList g
  | .purify u v w =>
      [(thresholdOriginal u, thresholdAux g 0),
       (thresholdAux g 0, thresholdAux g 1),
       (thresholdAux g 1, thresholdAux g 2),
       (thresholdAux g 2, thresholdOriginal w),
       (thresholdOriginal u, thresholdAux g 3),
       (thresholdAux g 1, thresholdAux g 3),
       (thresholdAux g 3, thresholdOriginal v)]

theorem thresholdUnusedCycleList_mem_iff
    {n m : ℕ} (g : Fin m)
    (e : ThresholdGadgetVertex n m ×
      ThresholdGadgetVertex n m) :
    e ∈ thresholdUnusedCycleList g ↔
      e ∈ thresholdUnusedCycle g := by
  simp [thresholdUnusedCycleList, thresholdUnusedCycle]

theorem thresholdGateEdgeList_mem_iff
    {n m : ℕ} (g : Fin m) (gate : PureGate n)
    (e : ThresholdGadgetVertex n m ×
      ThresholdGadgetVertex n m) :
    e ∈ thresholdGateEdgeList g gate ↔
      e ∈ thresholdGateEdges g gate := by
  cases gate <;>
    simp [thresholdGateEdgeList, thresholdGateEdges,
      thresholdUnusedCycleList_mem_iff,
      thresholdUnusedCycleList, thresholdUnusedCycle] <;> tauto

theorem thresholdGateEdgeList_length_le_seven
    {n m : ℕ} (g : Fin m) (gate : PureGate n) :
    (thresholdGateEdgeList g gate).length ≤ 7 := by
  cases gate <;>
    simp [thresholdGateEdgeList, thresholdUnusedCycleList]

/-- Convert an abstract gadget edge to the dense row/column addresses. -/
def thresholdEdgeAddress {n m : ℕ}
    (e : ThresholdGadgetVertex n m ×
      ThresholdGadgetVertex n m) :
    Fin (n + m * 4) × Fin (n + m * 4) :=
  ((thresholdGadgetVertexEquiv n m) e.1,
    (thresholdGadgetVertexEquiv n m) e.2)

/-- Gate-order concatenation of all sparse dense-address edges. -/
def thresholdCircuitEdgeList {n m : ℕ}
    (C : PureCircuit n m) :
    List (Fin (n + m * 4) × Fin (n + m * 4)) :=
  (List.finRange m).flatMap fun g =>
    (thresholdGateEdgeList g (C.gate g)).map
      thresholdEdgeAddress

theorem thresholdCircuitEdgeList_mem_iff
    {n m : ℕ} (C : PureCircuit n m)
    (i j : Fin (n + m * 4)) :
    (i, j) ∈ thresholdCircuitEdgeList C ↔
      (thresholdGraphOfPureCircuit C).edge i j = true := by
  constructor
  · intro h
    obtain ⟨g, _, hgate⟩ := List.mem_flatMap.mp h
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hgate
    have hgateSet : e ∈ thresholdGateEdges g (C.gate g) :=
      (thresholdGateEdgeList_mem_iff g (C.gate g) e).mp he
    have hall : e ∈ thresholdGadgetEdges C := by
      exact Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_univ g, hgateSet⟩
    have haddr : thresholdEdgeAddress e = (i, j) := heq
    have heqPair :
        e = ((thresholdGadgetVertexEquiv n m).symm i,
          (thresholdGadgetVertexEquiv n m).symm j) := by
      apply Prod.ext
      · have := congrArg Prod.fst haddr
        simpa [thresholdEdgeAddress] using
          congrArg (thresholdGadgetVertexEquiv n m).symm this
      · have := congrArg Prod.snd haddr
        simpa [thresholdEdgeAddress] using
          congrArg (thresholdGadgetVertexEquiv n m).symm this
    simpa [thresholdGraphOfPureCircuit, heqPair] using hall
  · intro hedge
    have hset :
        ((thresholdGadgetVertexEquiv n m).symm i,
          (thresholdGadgetVertexEquiv n m).symm j) ∈
          thresholdGadgetEdges C := by
      simpa [thresholdGraphOfPureCircuit] using hedge
    obtain ⟨g, _, hg⟩ :=
      Finset.mem_biUnion.mp hset
    apply List.mem_flatMap.mpr
    refine ⟨g, List.mem_finRange g, ?_⟩
    apply List.mem_map.mpr
    refine ⟨((thresholdGadgetVertexEquiv n m).symm i,
      (thresholdGadgetVertexEquiv n m).symm j),
      ?_, ?_⟩
    · exact (thresholdGateEdgeList_mem_iff g (C.gate g) _).mpr hg
    · simp [thresholdEdgeAddress]

theorem thresholdCircuitEdgeList_length_le
    {n m : ℕ} (C : PureCircuit n m) :
    (thresholdCircuitEdgeList C).length ≤ 7 * m := by
  unfold thresholdCircuitEdgeList
  calc
    ((List.finRange m).flatMap fun g =>
      (thresholdGateEdgeList g (C.gate g)).map
        thresholdEdgeAddress).length =
        ∑ g : Fin m,
          (thresholdGateEdgeList g (C.gate g)).length := by
            rw [List.length_flatMap]
            rw [← List.sum_toFinset
              (fun g : Fin m =>
                ((thresholdGateEdgeList g (C.gate g)).map
                  thresholdEdgeAddress).length)
              (List.nodup_finRange m)]
            simp
    _ ≤ ∑ _g : Fin m, 7 := by
      apply Finset.sum_le_sum
      intro g _
      exact thresholdGateEdgeList_length_le_seven g (C.gate g)
    _ = 7 * m := by simp [mul_comm]

end FairDivision.FE.Hardness
