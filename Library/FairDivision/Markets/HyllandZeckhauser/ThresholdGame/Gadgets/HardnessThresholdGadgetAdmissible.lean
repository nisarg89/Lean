import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetAuxDegree

/-!
# The restricted Pure-Circuit gadget is an admissible threshold graph

The source promise gives exactly one producing gate and one consuming gate
per original node. Four reserved slots per gate have explicit local
neighborhoods. A positive vertex-count premise is separate because the empty
circuit otherwise satisfies the incidence promise vacuously.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdGraphOfPureCircuit_isAdmissible
    (hpositive : 0 < n + m * 4)
    (hC : C.WellFormed) :
    (thresholdGraphOfPureCircuit C).IsAdmissible := by
  apply thresholdGraph_admissible_of_typed_bounds C hpositive
  · intro y
    cases y with
    | inl v =>
        exact thresholdTypedInNeighbors_original_card_le_two C hC v
    | inr gs =>
        rcases gs with ⟨g, s⟩
        exact thresholdTypedInNeighbors_aux_card_le_two C g s
  · intro x
    cases x with
    | inl v =>
        exact ⟨thresholdTypedOutNeighbors_original_card_pos C hC v,
          thresholdTypedOutNeighbors_original_card_le_two C hC v⟩
    | inr gs =>
        rcases gs with ⟨g, s⟩
        exact thresholdTypedOutNeighbors_aux_card_bounds C g s

end FairDivision.FE.Hardness
