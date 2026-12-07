import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetCycleIncoming

/-!
# Reduce global FE threshold neighborhoods to one gate

The restricted Pure-Circuit promise gives a unique producer and consumer for
each original node. Auxiliary nodes are owned by their address's gate without
a source promise. These finite-filter equalities are the input to degree and
incoming-sum calculations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (C : PureCircuit n m)

theorem thresholdTypedInNeighbors_aux_eq
    (g : Fin m) (s : Fin 4) :
    typedInNeighbors C (thresholdAux g s) =
      Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
        (x, thresholdAux g s) ∈ thresholdGateEdges g (C.gate g)) := by
  ext x
  simpa [typedInNeighbors] using
    (thresholdGadgetEdges_target_aux_iff C g s x)

theorem thresholdTypedInNeighbors_original_eq
    (hC : C.WellFormed) (g : Fin m) (v : Fin n)
    (hgv : v ∈ (C.gate g).outputs) :
    typedInNeighbors C (thresholdOriginal v) =
      Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
        (x, thresholdOriginal v) ∈ thresholdGateEdges g (C.gate g)) := by
  ext x
  simpa [typedInNeighbors] using
    (thresholdGadgetEdges_target_original_iff C hC g v hgv x)

theorem thresholdTypedOutNeighbors_original_eq
    (hC : C.WellFormed) (g : Fin m) (v : Fin n)
    (hgv : v ∈ (C.gate g).inputs) :
    typedOutNeighbors C (thresholdOriginal v) =
      Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
        (thresholdOriginal v, y) ∈ thresholdGateEdges g (C.gate g)) := by
  ext y
  simpa [typedOutNeighbors] using
    (thresholdGadgetEdges_source_original_iff C hC g v hgv y)

end FairDivision.FE.Hardness
