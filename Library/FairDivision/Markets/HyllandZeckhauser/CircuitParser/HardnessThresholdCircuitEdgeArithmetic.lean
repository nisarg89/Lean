import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeIndices
import Mathlib.Tactic

/-!
# Direct arithmetic addresses of circuit gadget edges

The physical gate writer needs only a few additions and multiplications.
These identities remove the finite-type equivalences from the semantic
edge list and express each store address as `column + N * row`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Original wire vertices retain their input wire addresses. -/
theorem thresholdOriginal_address {n m : ℕ} (v : Fin n) :
    ((thresholdGadgetVertexEquiv n m)
      (thresholdOriginal v)).val = v.val := by
  simp [thresholdGadgetVertexEquiv, thresholdOriginal]

/-- The four auxiliary slots of gate `g` are consecutive after the wires. -/
theorem thresholdAux_address {n m : ℕ}
    (g : Fin m) (slot : Fin 4) :
    ((thresholdGadgetVertexEquiv n m)
      (thresholdAux g slot)).val =
        n + slot.val + 4 * g.val := by
  simp [thresholdGadgetVertexEquiv, thresholdAux,
    finProdFinEquiv, Nat.mul_comm, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm]

/-- Row-major position of one directed edge. -/
theorem thresholdEdgeAddress_index {n m : ℕ}
    (e : ThresholdGadgetVertex n m ×
      ThresholdGadgetVertex n m) :
    (finProdFinEquiv (thresholdEdgeAddress e)).val =
      ((thresholdGadgetVertexEquiv n m) e.2).val +
        (n + m * 4) *
          ((thresholdGadgetVertexEquiv n m) e.1).val := by
  rfl

/-- One gate's sparse row-major positions in the exact public order. -/
def thresholdGateNumericIndices {n m : ℕ}
    (g : Fin m) (gate : PureGate n) : List ℕ :=
  (thresholdGateEdgeList g gate).map fun e =>
    (finProdFinEquiv (thresholdEdgeAddress e)).val

/-- The gate writer has a fixed maximum of seven stores. -/
theorem thresholdGateNumericIndices_length_le_seven
    {n m : ℕ} (g : Fin m) (gate : PureGate n) :
    (thresholdGateNumericIndices g gate).length ≤ 7 := by
  simpa [thresholdGateNumericIndices] using
    thresholdGateEdgeList_length_le_seven g gate

/-- Concatenating the gate-wise numeric records gives the graph marker
index array, so a gate parser need not reconstruct any finite graph. -/
theorem thresholdCircuitEdgeIndexList_eq_gateIndices
    {n m : ℕ} (C : PureCircuit n m) :
    thresholdCircuitEdgeIndexList C =
      (List.finRange m).flatMap
        (fun g => thresholdGateNumericIndices g (C.gate g)) := by
  simp [thresholdCircuitEdgeIndexList,
    thresholdCircuitEdgeList,
    thresholdGateNumericIndices,
    List.map_flatMap, List.map_map,
    Function.comp_def]

/-- A non-PURIFY gate uses the same fixed four-cycle addresses. -/
def thresholdCycleNumericIndices (n m : ℕ) (g : Fin m) :
    List ℕ :=
  let N := n + m * 4
  let a (s : ℕ) := n + s + 4 * g.val
  [a 1 + N * a 0,
   a 2 + N * a 1,
   a 3 + N * a 2,
   a 0 + N * a 3]

/-- A gate contributes an entirely elementary list of numeric positions.
The list order is the order in the manuscript gadget, including the
unlabeled intermediate PURIFY vertex. -/
def thresholdGateNumericFormula {n m : ℕ}
    (g : Fin m) : PureGate n → List ℕ
  | .neg u v =>
      (v.val + (n + m * 4) * u.val) ::
        thresholdCycleNumericIndices n m g
  | .nor u v w =>
      [w.val + (n + m * 4) * u.val,
       w.val + (n + m * 4) * v.val] ++
        thresholdCycleNumericIndices n m g
  | .purify u v w =>
      let N := n + m * 4
      let a (s : ℕ) := n + s + 4 * g.val
      [a 0 + N * u.val,
       a 1 + N * a 0,
       a 2 + N * a 1,
       w.val + N * a 2,
       a 3 + N * u.val,
       a 3 + N * a 1,
       v.val + N * a 3]

/-- Arithmetic formulas agree with the abstract gadget's edge order. -/
theorem thresholdGateNumericIndices_eq_formula
    {n m : ℕ} (g : Fin m) (gate : PureGate n) :
    thresholdGateNumericIndices g gate =
      thresholdGateNumericFormula g gate := by
  cases gate <;>
    simp [thresholdGateNumericIndices,
      thresholdGateNumericFormula,
      thresholdGateEdgeList,
      thresholdUnusedCycleList,
      thresholdCycleNumericIndices,
      thresholdEdgeAddress_index, thresholdEdgeAddress,
      thresholdOriginal_address,
      thresholdAux_address,
      Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.mul_comm]

/-- Final numeric form of the sparse circuit-to-graph index list. -/
theorem thresholdCircuitEdgeIndexList_eq_numeric
    {n m : ℕ} (C : PureCircuit n m) :
    thresholdCircuitEdgeIndexList C =
      (List.finRange m).flatMap
        (fun g => thresholdGateNumericFormula g (C.gate g)) := by
  rw [thresholdCircuitEdgeIndexList_eq_gateIndices]
  congr 1
  funext g
  exact thresholdGateNumericIndices_eq_formula g (C.gate g)

end FairDivision.FE.Hardness
