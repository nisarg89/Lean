import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreeRootBase
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockProducer
import Mathlib.Tactic

/-!
# Unique-producer proof for the free unary-root base

The constant gadget retains its twelve uniquely produced wires. Each
unary root and its companion are produced by exactly one of their two
NOT-cycle gates. All cycle ports are distinct by their Boolean tags.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The concrete free-root base satisfies the raw Pure-Circuit
producer promise for every pair of dimensions. -/
theorem freeRootBaseCircuit_producerWellFormed
    (N M : ℕ) :
    (freeRootBaseCircuit N M).ProducerWellFormed := by
  let wireCode := freeRootWireCode N M
  let gateCode := freeRootGateCode N M
  constructor
  · intro h
    rcases htag : gateCode.symm h with g | ⟨i, branch⟩
    · have hh : gateCode (.inl g) = h := by
        simpa [htag] using gateCode.apply_symm_apply h
      subst h
      rw [freeRootBaseCircuit_constant_gate]
      apply PureGate.mapWires_wellFormed
        (fun u => wireCode (.inl u))
      · intro u v huv
        have htags := wireCode.injective huv
        simpa using htags
      · exact constantBaseCircuit_producerWellFormed.1 g
    · cases branch
      · have hh : gateCode (.inr (i, false)) = h := by
          simpa [htag] using gateCode.apply_symm_apply h
        subst h
        rw [freeRootBaseCircuit_root_gate]
        intro heq
        have htags := wireCode.injective heq
        simp [freeUnaryRoot, freeUnaryRootCompanion] at htags
      · have hh : gateCode (.inr (i, true)) = h := by
          simpa [htag] using gateCode.apply_symm_apply h
        subst h
        rw [freeRootBaseCircuit_companion_gate]
        intro heq
        have htags := wireCode.injective heq
        simp [freeUnaryRoot, freeUnaryRootCompanion] at htags
  · intro v
    rcases hvtag : wireCode.symm v with u | ⟨i, branch⟩
    · have hv : v = wireCode (.inl u) := by
        simpa [hvtag] using
          (wireCode.apply_symm_apply v).symm
      obtain ⟨g, hg, hunique⟩ :=
        constantBaseCircuit_producerWellFormed.2 u
      refine ⟨gateCode (.inl g), ?_, ?_⟩
      · change v ∈ ((freeRootBaseCircuit N M).gate
          (freeRootGateCode N M (.inl g))).outputs
        rw [hv, freeRootBaseCircuit_constant_gate,
          PureGate.mapWires_outputs]
        exact Finset.mem_image.mpr ⟨u, hg, rfl⟩
      · intro other hother
        rcases htag : gateCode.symm other with g' | ⟨j, b⟩
        · have ho : other = gateCode (.inl g') := by
            simpa [htag] using
              (gateCode.apply_symm_apply other).symm
          rw [ho, hv, freeRootBaseCircuit_constant_gate,
            PureGate.mapWires_outputs] at hother
          obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hother
          have huu : u' = u := by
            have htags := wireCode.injective heq
            simpa using htags
          subst u'
          have hgg : g' = g := hunique g' hu'
          simpa [ho, hgg]
        · cases b
          · have ho : other = gateCode (.inr (j, false)) := by
              simpa [htag] using
                (gateCode.apply_symm_apply other).symm
            rw [ho, hv, freeRootBaseCircuit_root_gate] at hother
            simp only [PureGate.outputs] at hother
            have hbad := wireCode.injective
              (Finset.mem_singleton.mp hother)
            cases hbad
          · have ho : other = gateCode (.inr (j, true)) := by
              simpa [htag] using
                (gateCode.apply_symm_apply other).symm
            rw [ho, hv, freeRootBaseCircuit_companion_gate] at hother
            simp only [PureGate.outputs] at hother
            have hbad := wireCode.injective
              (Finset.mem_singleton.mp hother)
            cases hbad
    · cases branch
      · have hv : v = freeUnaryRoot i := by
          simpa [hvtag, freeUnaryRoot] using
            (wireCode.apply_symm_apply v).symm
        refine ⟨gateCode (.inr (i, false)), ?_, ?_⟩
        · change v ∈ ((freeRootBaseCircuit N M).gate
            (freeRootGateCode N M (.inr (i, false)))).outputs
          rw [hv, freeRootBaseCircuit_root_gate]
          simp [PureGate.outputs]
        · intro other hother
          rcases htag : gateCode.symm other with g | ⟨j, b⟩
          · have ho : other = gateCode (.inl g) := by
              simpa [htag] using
                (gateCode.apply_symm_apply other).symm
            rw [ho, hv, freeRootBaseCircuit_constant_gate,
              PureGate.mapWires_outputs] at hother
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hother
            have hbad := wireCode.injective heq
            cases hbad
          · cases b
            · have ho : other = gateCode (.inr (j, false)) := by
                simpa [htag] using
                  (gateCode.apply_symm_apply other).symm
              rw [ho, hv, freeRootBaseCircuit_root_gate] at hother
              simp only [PureGate.outputs] at hother
              have htags := wireCode.injective
                (Finset.mem_singleton.mp hother)
              have hij : i = j := by
                simpa [freeUnaryRoot] using htags
              simpa [ho, hij]
            · have ho : other = gateCode (.inr (j, true)) := by
                simpa [htag] using
                  (gateCode.apply_symm_apply other).symm
              rw [ho, hv, freeRootBaseCircuit_companion_gate] at hother
              simp only [PureGate.outputs] at hother
              have htags := wireCode.injective
                (Finset.mem_singleton.mp hother)
              simp [freeUnaryRoot, freeUnaryRootCompanion] at htags
      · have hv : v = freeUnaryRootCompanion i := by
          simpa [hvtag, freeUnaryRootCompanion] using
            (wireCode.apply_symm_apply v).symm
        refine ⟨gateCode (.inr (i, true)), ?_, ?_⟩
        · change v ∈ ((freeRootBaseCircuit N M).gate
            (freeRootGateCode N M (.inr (i, true)))).outputs
          rw [hv, freeRootBaseCircuit_companion_gate]
          simp [PureGate.outputs]
        · intro other hother
          rcases htag : gateCode.symm other with g | ⟨j, b⟩
          · have ho : other = gateCode (.inl g) := by
              simpa [htag] using
                (gateCode.apply_symm_apply other).symm
            rw [ho, hv, freeRootBaseCircuit_constant_gate,
              PureGate.mapWires_outputs] at hother
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hother
            have hbad := wireCode.injective heq
            cases hbad
          · cases b
            · have ho : other = gateCode (.inr (j, false)) := by
                simpa [htag] using
                  (gateCode.apply_symm_apply other).symm
              rw [ho, hv, freeRootBaseCircuit_root_gate] at hother
              simp only [PureGate.outputs] at hother
              have htags := wireCode.injective
                (Finset.mem_singleton.mp hother)
              simp [freeUnaryRoot, freeUnaryRootCompanion] at htags
            · have ho : other = gateCode (.inr (j, true)) := by
                simpa [htag] using
                  (gateCode.apply_symm_apply other).symm
              rw [ho, hv, freeRootBaseCircuit_companion_gate] at hother
              simp only [PureGate.outputs] at hother
              have htags := wireCode.injective
                (Finset.mem_singleton.mp hother)
              have hij : i = j := by
                simpa [freeUnaryRootCompanion] using htags
              simpa [ho, hij]

end FairDivision.FE.Hardness
