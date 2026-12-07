import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedArray
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPathTagClasses

/-!
# Local well-formedness of every expanded gate

The old gate outputs are kept as old-wire tags. Every raw input reads its
own fresh occurrence leaf, so its rewritten gate uses distinct names.
The added PURIFY, NOR, and closing NOT gates are locally well formed by
the path-class and no-self-loop lemmas. This covers only the local gate
condition; the global producer and consumer port bijections are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Rewiring one locally well-formed raw gate through its dedicated input
leaves keeps all named nodes distinct. -/
theorem taggedRawGate_wellFormed
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (g : Fin gates) :
    ((C.gate g).rewireInputs
      (fun u => wireCode (C.oldTag u))
      (fun u => wireCode (C.copyTag g u))).WellFormed := by
  have hlocal := hC.1 g
  cases hgate : C.gate g with
  | neg u v =>
      have hinput (raw : PureGate n) (hr : raw = .neg u v)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      have hcopy : C.copyTag g u = C.leafTag ⟨g, ⟨0, by simp [hgate, PureGate.inputArity]⟩⟩ := by
        simpa [hinput (C.gate g) hgate] using
          C.copyTag_at_input hC g ⟨0, by simp [hgate, PureGate.inputArity]⟩
      simp [hgate, PureGate.rewireInputs, PureGate.WellFormed, hcopy,
        leafTag, oldTag]
  | nor u v w =>
      have hinput (raw : PureGate n) (hr : raw = .nor u v w)
          (k : Fin raw.inputArity) :
          raw.inputAt k = if k.val = 0 then u else v := by
        subst raw
        rfl
      have hcopy₀ : C.copyTag g u =
          C.leafTag ⟨g, ⟨0, by simp [hgate, PureGate.inputArity]⟩⟩ := by
        simpa [hinput (C.gate g) hgate] using
          C.copyTag_at_input hC g ⟨0, by simp [hgate, PureGate.inputArity]⟩
      have hcopy₁ : C.copyTag g v =
          C.leafTag ⟨g, ⟨1, by simp [hgate, PureGate.inputArity]⟩⟩ := by
        simpa [hinput (C.gate g) hgate] using
          C.copyTag_at_input hC g ⟨1, by simp [hgate, PureGate.inputArity]⟩
      simp [hgate, PureGate.rewireInputs, PureGate.WellFormed,
        hcopy₀, hcopy₁, leafTag, oldTag]
  | purify u v w =>
      have hinput (raw : PureGate n) (hr : raw = .purify u v w)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      have hcopy : C.copyTag g u = C.leafTag ⟨g, ⟨0, by simp [hgate, PureGate.inputArity]⟩⟩ := by
        simpa [hinput (C.gate g) hgate] using
          C.copyTag_at_input hC g ⟨0, by simp [hgate, PureGate.inputArity]⟩
      have hl : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
        simpa [hgate, PureGate.WellFormed] using hlocal
      have hvw : v ≠ w := hl.2.2
      simp [hgate, PureGate.rewireInputs, PureGate.WellFormed,
        hcopy, leafTag, oldTag, hvw]

/-- Each tagged gate has distinct input and output names. -/
theorem taggedGate_wellFormed
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (tag : C.ClosedGateTag) :
    (C.taggedGate wireCode tag).WellFormed := by
  rcases tag with g | tag
  · exact C.taggedRawGate_wellFormed hC wireCode g
  rcases tag with slot | tag
  · change (PureGate.purify
        (wireCode (C.fanoutInputTag slot))
        (wireCode (C.leafTag slot))
        (wireCode (C.continuationTag slot))).WellFormed
    exact ⟨fun h => C.fanoutInputTag_ne_leafTag slot (wireCode.injective h),
      fun h => C.fanoutInputTag_ne_continuationTag slot (wireCode.injective h),
      by simp [leafTag, continuationTag]⟩
  rcases tag with u | b
  · change (PureGate.nor
        (wireCode (C.sinkNorInputTag u))
        (wireCode (C.fanoutSinkTag u))
        (wireCode (C.sinkNorTag u))).WellFormed
    exact ⟨fun h => C.sinkNorInputTag_ne_fanoutSinkTag u u (wireCode.injective h),
      fun h => C.sinkNorInputTag_ne_sinkNorTag u (wireCode.injective h),
      fun h => C.fanoutSinkTag_ne_sinkNorTag u u (wireCode.injective h)⟩
  cases b
  · change (PureGate.neg (wireCode (C.cycleTag false))
        (wireCode (C.cycleTag true))).WellFormed
    intro h
    have heq := wireCode.injective h
    simp [cycleTag] at heq
  · change (PureGate.neg (wireCode C.closureRootTag)
        (wireCode (C.cycleTag false))).WellFormed
    exact fun h => C.closureRootTag_ne_cycleTag_false (wireCode.injective h)

/-- The concrete expanded circuit satisfies the local component of the
restricted source promise. -/
theorem taggedCircuit_locally_wellFormed
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount) :
    ∀ h, ((C.taggedCircuit wireCode gateCode).gate h).WellFormed := by
  intro h
  exact C.taggedGate_wellFormed hC wireCode (gateCode.symm h)

end PureCircuit
end FairDivision.FE.Hardness
