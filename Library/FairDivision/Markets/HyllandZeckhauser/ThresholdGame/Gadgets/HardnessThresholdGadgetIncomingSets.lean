import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetStep
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetLocalFilters
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetIncoming

/-!
# Exact full-graph incoming sets for FE threshold gadgets

The local gate tables are transported through unique producers for original
outputs and same-gate ownership for reserved auxiliary slots. These set
identities are the input to the numerical solution-decoding theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m) (g : Fin m)

theorem thresholdTypedInNeighbors_purify_a
    (u v w : Fin n) (hgate : C.gate g = .purify u v w) :
    typedInNeighbors C (thresholdAux g 0) = {thresholdOriginal u} := by
  rw [thresholdTypedInNeighbors_aux_eq C g 0]
  ext x
  simp [hgate, thresholdPurify_incoming_a]

theorem thresholdTypedInNeighbors_purify_b
    (u v w : Fin n) (hgate : C.gate g = .purify u v w) :
    typedInNeighbors C (thresholdAux g 1) = {thresholdAux g 0} := by
  rw [thresholdTypedInNeighbors_aux_eq C g 1]
  ext x
  simp [hgate, thresholdPurify_incoming_b]

theorem thresholdTypedInNeighbors_purify_d
    (u v w : Fin n) (hgate : C.gate g = .purify u v w) :
    typedInNeighbors C (thresholdAux g 2) = {thresholdAux g 1} := by
  rw [thresholdTypedInNeighbors_aux_eq C g 2]
  ext x
  simp [hgate, thresholdPurify_incoming_d]

theorem thresholdTypedInNeighbors_purify_c
    (u v w : Fin n) (hgate : C.gate g = .purify u v w) :
    typedInNeighbors C (thresholdAux g 3) =
      {thresholdOriginal u, thresholdAux g 1} := by
  rw [thresholdTypedInNeighbors_aux_eq C g 3]
  ext x
  simp [hgate, thresholdPurify_incoming_c]

theorem thresholdTypedInNeighbors_neg_output
    (hC : C.WellFormed) (u v : Fin n)
    (hgate : C.gate g = .neg u v) :
    typedInNeighbors C (thresholdOriginal v) = {thresholdOriginal u} := by
  have hgv : v ∈ (C.gate g).outputs := by simp [hgate, PureGate.outputs]
  rw [thresholdTypedInNeighbors_original_eq C hC g v hgv]
  ext x
  simp [hgate, thresholdNot_incoming_output]

theorem thresholdTypedInNeighbors_nor_output
    (hC : C.WellFormed) (u v w : Fin n)
    (hgate : C.gate g = .nor u v w) :
    typedInNeighbors C (thresholdOriginal w) =
      {thresholdOriginal u, thresholdOriginal v} := by
  have hgw : w ∈ (C.gate g).outputs := by simp [hgate, PureGate.outputs]
  rw [thresholdTypedInNeighbors_original_eq C hC g w hgw]
  ext x
  simp [hgate, thresholdNor_incoming_output]

theorem thresholdTypedInNeighbors_purify_output₁
    (hC : C.WellFormed) (u v w : Fin n) (hvw : v ≠ w)
    (hgate : C.gate g = .purify u v w) :
    typedInNeighbors C (thresholdOriginal v) = {thresholdAux g 3} := by
  have hgv : v ∈ (C.gate g).outputs := by simp [hgate, PureGate.outputs]
  rw [thresholdTypedInNeighbors_original_eq C hC g v hgv]
  ext x
  simp [hgate, thresholdPurify_incoming_output₁, hvw]

theorem thresholdTypedInNeighbors_purify_output₂
    (hC : C.WellFormed) (u v w : Fin n) (hvw : v ≠ w)
    (hgate : C.gate g = .purify u v w) :
    typedInNeighbors C (thresholdOriginal w) = {thresholdAux g 2} := by
  have hgw : w ∈ (C.gate g).outputs := by simp [hgate, PureGate.outputs]
  rw [thresholdTypedInNeighbors_original_eq C hC g w hgw]
  ext x
  simp [hgate, thresholdPurify_incoming_output₂, hvw]

end FairDivision.FE.Hardness
