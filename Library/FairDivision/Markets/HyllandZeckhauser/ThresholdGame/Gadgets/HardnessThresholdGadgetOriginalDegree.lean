import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetDegrees

/-!
# Local degree bounds at original Pure-Circuit nodes

These bounds do not require a gate's named nodes to be distinct: even if two
listed edges coincide, their neighbor sets only get smaller. The restricted
source promise is used later to select the unique producer or consumer gate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {n m : ℕ} (g : Fin m) (gate : PureGate n) (v : Fin n)

theorem thresholdGate_original_in_card_le_two :
    (Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
      (x, thresholdOriginal v) ∈ thresholdGateEdges g gate)).card ≤ 2 := by
  cases gate with
  | neg u w =>
      have hsub :
          Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
            (x, thresholdOriginal v) ∈ thresholdGateEdges g (.neg u w)) ⊆
            ({thresholdOriginal u} : Finset (ThresholdGadgetVertex n m)) := by
        intro x hx
        simp_all [thresholdGateEdges, thresholdUnusedCycle,
          thresholdOriginal, thresholdAux] <;> aesop
      exact (Finset.card_le_card hsub).trans (by simp)
  | nor u w z =>
      have hsub :
          Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
            (x, thresholdOriginal v) ∈ thresholdGateEdges g (.nor u w z)) ⊆
            ({thresholdOriginal u, thresholdOriginal w} :
              Finset (ThresholdGadgetVertex n m)) := by
        intro x hx
        simp_all [thresholdGateEdges, thresholdUnusedCycle,
          thresholdOriginal, thresholdAux] <;> aesop
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  | purify u w z =>
      have hsub :
          Finset.univ.filter (fun x : ThresholdGadgetVertex n m =>
            (x, thresholdOriginal v) ∈ thresholdGateEdges g (.purify u w z)) ⊆
            ({thresholdAux g 2, thresholdAux g 3} :
              Finset (ThresholdGadgetVertex n m)) := by
        intro x hx
        simp_all [thresholdGateEdges, thresholdOriginal,
          thresholdAux] <;> aesop
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem thresholdGate_original_out_card_le_two :
    (Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
      (thresholdOriginal v, y) ∈ thresholdGateEdges g gate)).card ≤ 2 := by
  cases gate with
  | neg u w =>
      have hsub :
          Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
            (thresholdOriginal v, y) ∈ thresholdGateEdges g (.neg u w)) ⊆
            ({thresholdOriginal w} : Finset (ThresholdGadgetVertex n m)) := by
        intro y hy
        simp_all [thresholdGateEdges, thresholdUnusedCycle,
          thresholdOriginal, thresholdAux] <;> aesop
      exact (Finset.card_le_card hsub).trans (by simp)
  | nor u w z =>
      have hsub :
          Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
            (thresholdOriginal v, y) ∈ thresholdGateEdges g (.nor u w z)) ⊆
            ({thresholdOriginal z} : Finset (ThresholdGadgetVertex n m)) := by
        intro y hy
        simp_all [thresholdGateEdges, thresholdUnusedCycle,
          thresholdOriginal, thresholdAux] <;> aesop
      exact (Finset.card_le_card hsub).trans (by simp)
  | purify u w z =>
      have hsub :
          Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
            (thresholdOriginal v, y) ∈ thresholdGateEdges g (.purify u w z)) ⊆
            ({thresholdAux g 0, thresholdAux g 3} :
              Finset (ThresholdGadgetVertex n m)) := by
        intro y hy
        simp_all [thresholdGateEdges, thresholdOriginal,
          thresholdAux] <;> aesop
      exact (Finset.card_le_card hsub).trans Finset.card_le_two


/-- A gate that reads an original node supplies at least one outgoing edge. -/
theorem thresholdGate_original_out_nonempty
    (hinput : v ∈ gate.inputs) :
    (Finset.univ.filter (fun y : ThresholdGadgetVertex n m =>
      (thresholdOriginal v, y) ∈ thresholdGateEdges g gate)).Nonempty := by
  cases gate with
  | neg u w =>
      have hv : v = u := by simpa [PureGate.inputs] using hinput
      subst v
      refine ⟨thresholdOriginal w, ?_⟩
      simp [thresholdGateEdges, thresholdOriginal]
  | nor u w z =>
      have hv : v = u ∨ v = w := by
        simpa [PureGate.inputs] using hinput
      refine ⟨thresholdOriginal z, ?_⟩
      rcases hv with rfl | rfl
      · simp [thresholdGateEdges, thresholdOriginal]
      · simp [thresholdGateEdges, thresholdOriginal]
  | purify u w z =>
      have hv : v = u := by simpa [PureGate.inputs] using hinput
      subst v
      refine ⟨thresholdAux g 0, ?_⟩
      simp [thresholdGateEdges, thresholdOriginal, thresholdAux]

/-- Unique production bounds every original node's global indegree. -/
theorem thresholdTypedInNeighbors_original_card_le_two
    (C : PureCircuit n m) (hC : C.WellFormed) (v : Fin n) :
    (typedInNeighbors C (thresholdOriginal v)).card ≤ 2 := by
  have hproducer := hC.2.1
  obtain ⟨g, hgv, _⟩ := hproducer v
  rw [thresholdTypedInNeighbors_original_eq C hC g v hgv]
  exact thresholdGate_original_in_card_le_two g (C.gate g) v

/-- Unique consumption bounds every original node's global outdegree. -/
theorem thresholdTypedOutNeighbors_original_card_le_two
    (C : PureCircuit n m) (hC : C.WellFormed) (v : Fin n) :
    (typedOutNeighbors C (thresholdOriginal v)).card ≤ 2 := by
  have hconsumer := hC.2.2
  obtain ⟨g, hgv, _⟩ := hconsumer v
  rw [thresholdTypedOutNeighbors_original_eq C hC g v hgv]
  exact thresholdGate_original_out_card_le_two g (C.gate g) v

/-- Unique consumption also gives positive global outdegree. -/
theorem thresholdTypedOutNeighbors_original_card_pos
    (C : PureCircuit n m) (hC : C.WellFormed) (v : Fin n) :
    1 ≤ (typedOutNeighbors C (thresholdOriginal v)).card := by
  have hconsumer := hC.2.2
  obtain ⟨g, hgv, _⟩ := hconsumer v
  rw [thresholdTypedOutNeighbors_original_eq C hC g v hgv]
  exact Finset.one_le_card.mpr
    (thresholdGate_original_out_nonempty g (C.gate g) v hgv)

end FairDivision.FE.Hardness
