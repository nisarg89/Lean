import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetOriginalDegree
import Mathlib.Tactic.FinCases

/-!
# Auxiliary-slot degree bounds for the FE threshold-gadget graph

Each gate's four reserved slots form either the four-vertex PURIFY gadget or
an isolated directed four-cycle. Both have one or two predecessors and one or
two successors at every slot. The exact gate-local filters are already proved;
this module reduces their cardinalities by finite slot enumeration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (g : Fin m) (gate : PureGate n) (s : Fin 4)

private def cyclePredecessor (g : Fin m) (s : Fin 4) :
    ThresholdGadgetVertex n m :=
  if s = 0 then thresholdAux g 3 else
  if s = 1 then thresholdAux g 0 else
  if s = 2 then thresholdAux g 1 else thresholdAux g 2

private def cycleSuccessor (g : Fin m) (s : Fin 4) :
    ThresholdGadgetVertex n m :=
  if s = 0 then thresholdAux g 1 else
  if s = 1 then thresholdAux g 2 else
  if s = 2 then thresholdAux g 3 else thresholdAux g 0

private def auxIncomingCandidates (g : Fin m) (gate : PureGate n)
    (s : Fin 4) : Finset (ThresholdGadgetVertex n m) :=
  match gate with
  | .neg _ _ => {cyclePredecessor g s}
  | .nor _ _ _ => {cyclePredecessor g s}
  | .purify u _ _ =>
      if s = 0 then {thresholdOriginal u} else
      if s = 1 then {thresholdAux g 0} else
      if s = 2 then {thresholdAux g 1} else
        {thresholdOriginal u, thresholdAux g 1}

private def auxOutgoingCandidates (g : Fin m) (gate : PureGate n)
    (s : Fin 4) : Finset (ThresholdGadgetVertex n m) :=
  match gate with
  | .neg _ _ => {cycleSuccessor g s}
  | .nor _ _ _ => {cycleSuccessor g s}
  | .purify _ v w =>
      if s = 0 then {thresholdAux g 1} else
      if s = 1 then {thresholdAux g 2, thresholdAux g 3} else
      if s = 2 then {thresholdOriginal w} else
        {thresholdOriginal v}

private theorem cycle_in_iff (x : ThresholdGadgetVertex n m) :
    (x, thresholdAux g s) ∈ thresholdUnusedCycle g ↔
      x = cyclePredecessor g s := by
  fin_cases s
  · simpa [cyclePredecessor] using thresholdUnusedCycle_incoming_0 g x
  · simpa [cyclePredecessor] using thresholdUnusedCycle_incoming_1 g x
  · simpa [cyclePredecessor] using thresholdUnusedCycle_incoming_2 g x
  · simpa [cyclePredecessor] using thresholdUnusedCycle_incoming_3 g x

private theorem cycle_out_iff (y : ThresholdGadgetVertex n m) :
    (thresholdAux g s, y) ∈ thresholdUnusedCycle g ↔
      y = cycleSuccessor g s := by
  fin_cases s
  · simpa [cycleSuccessor] using thresholdUnusedCycle_outgoing_0 g y
  · simpa [cycleSuccessor] using thresholdUnusedCycle_outgoing_1 g y
  · simpa [cycleSuccessor] using thresholdUnusedCycle_outgoing_2 g y
  · simpa [cycleSuccessor] using thresholdUnusedCycle_outgoing_3 g y

private theorem neg_aux_in_cycle (u v : Fin n)
    (x : ThresholdGadgetVertex n m) :
    (x, thresholdAux g s) ∈ thresholdGateEdges g (.neg u v) ↔
      (x, thresholdAux g s) ∈ thresholdUnusedCycle g := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

private theorem nor_aux_in_cycle (u v w : Fin n)
    (x : ThresholdGadgetVertex n m) :
    (x, thresholdAux g s) ∈ thresholdGateEdges g (.nor u v w) ↔
      (x, thresholdAux g s) ∈ thresholdUnusedCycle g := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

private theorem neg_aux_out_cycle (u v : Fin n)
    (y : ThresholdGadgetVertex n m) :
    (thresholdAux g s, y) ∈ thresholdGateEdges g (.neg u v) ↔
      (thresholdAux g s, y) ∈ thresholdUnusedCycle g := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

private theorem nor_aux_out_cycle (u v w : Fin n)
    (y : ThresholdGadgetVertex n m) :
    (thresholdAux g s, y) ∈ thresholdGateEdges g (.nor u v w) ↔
      (thresholdAux g s, y) ∈ thresholdUnusedCycle g := by
  simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

private theorem thresholdGate_aux_in_eq_candidates :
    Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
      (x, thresholdAux g s) ∈ thresholdGateEdges g gate) =
    auxIncomingCandidates g gate s := by
  cases gate with
  | neg u v =>
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [neg_aux_in_cycle g s u v x, cycle_in_iff g s x]
      simp [auxIncomingCandidates]
  | nor u v w =>
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [nor_aux_in_cycle g s u v w x, cycle_in_iff g s x]
      simp [auxIncomingCandidates]
  | purify u v w =>
      fin_cases s
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxIncomingCandidates] using (thresholdPurify_incoming_a g x u v w)
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxIncomingCandidates] using (thresholdPurify_incoming_b g x u v w)
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxIncomingCandidates] using (thresholdPurify_incoming_d g x u v w)
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxIncomingCandidates] using (thresholdPurify_incoming_c g x u v w)

private theorem thresholdGate_aux_out_eq_candidates :
    Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
      (thresholdAux g s, y) ∈ thresholdGateEdges g gate) =
    auxOutgoingCandidates g gate s := by
  cases gate with
  | neg u v =>
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [neg_aux_out_cycle g s u v y, cycle_out_iff g s y]
      simp [auxOutgoingCandidates]
  | nor u v w =>
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [nor_aux_out_cycle g s u v w y, cycle_out_iff g s y]
      simp [auxOutgoingCandidates]
  | purify u v w =>
      fin_cases s
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxOutgoingCandidates] using (thresholdPurify_outgoing_a g y u v w)
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxOutgoingCandidates] using (thresholdPurify_outgoing_b g y u v w)
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxOutgoingCandidates] using (thresholdPurify_outgoing_d g y u v w)
      · ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [auxOutgoingCandidates] using (thresholdPurify_outgoing_c g y u v w)

theorem thresholdGate_aux_in_card_le_two :
    (Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
      (x, thresholdAux g s) ∈ thresholdGateEdges g gate)).card ≤ 2 := by
  rw [thresholdGate_aux_in_eq_candidates]
  cases gate <;> fin_cases s <;>
    simp [auxIncomingCandidates, cyclePredecessor, Finset.card_le_two]

theorem thresholdGate_aux_out_card_bounds :
    1 ≤ (Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
      (thresholdAux g s, y) ∈ thresholdGateEdges g gate)).card ∧
    (Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
      (thresholdAux g s, y) ∈ thresholdGateEdges g gate)).card ≤ 2 := by
  rw [thresholdGate_aux_out_eq_candidates]
  cases gate <;> fin_cases s <;>
    simp [auxOutgoingCandidates, cycleSuccessor, Finset.card_le_two]

/-- Every auxiliary slot has the same finite bounds in the union graph. -/
theorem thresholdTypedInNeighbors_aux_card_le_two
    (C : PureCircuit n m) (g : Fin m) (s : Fin 4) :
    (typedInNeighbors C (thresholdAux g s)).card ≤ 2 := by
  rw [thresholdTypedInNeighbors_aux_eq C g s]
  exact thresholdGate_aux_in_card_le_two g (C.gate g) s

theorem thresholdTypedOutNeighbors_aux_card_bounds
    (C : PureCircuit n m) (g : Fin m) (s : Fin 4) :
    1 ≤ (typedOutNeighbors C (thresholdAux g s)).card ∧
      (typedOutNeighbors C (thresholdAux g s)).card ≤ 2 := by
  rw [thresholdTypedOutNeighbors_aux_eq C g s]
  exact thresholdGate_aux_out_card_bounds g (C.gate g) s

end FairDivision.FE.Hardness
