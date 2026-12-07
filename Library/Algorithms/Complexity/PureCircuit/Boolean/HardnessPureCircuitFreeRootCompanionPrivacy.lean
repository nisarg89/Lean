import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreeRootBase
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitGateSupportMap

/-!
# Private companion wires in the free-root base array

The first NOT gate writes each companion; the second NOT gate reads
it to write the corresponding unary root. No constant-gadget gate or
other root cycle mentions that companion. This exact finite support
claim is the starting point for repairing the old cycles after
selected-rank feedback.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Different unary inputs have different companion wires in the
free-root base. -/
theorem freeUnaryRootCompanion_injective
    {N M : ℕ} :
    Function.Injective
      (freeUnaryRootCompanion (N := N) (M := M)) := by
  intro i j hij
  have h := (freeRootWireCode N M).injective hij
  exact congrArg Prod.fst (Sum.inr.inj h)

/-- No companion wire is a root wire. -/
theorem freeUnaryRootCompanion_ne_root
    {N M : ℕ}
    (i j : Fin N × Fin M) :
    freeUnaryRootCompanion i ≠ freeUnaryRoot j := by
  intro h
  have htag := (freeRootWireCode N M).injective h
  have hbool : true = false :=
    congrArg Prod.snd (Sum.inr.inj htag)
  cases hbool

/-- No companion wire belongs to the constant-gadget block. -/
theorem freeUnaryRootCompanion_ne_constant
    {N M : ℕ}
    (i : Fin N × Fin M) (w : Fin 12) :
    freeUnaryRootCompanion i ≠
      freeRootWireCode N M (.inl w) := by
  intro h
  have htag := (freeRootWireCode N M).injective h
  cases htag

/-- In the actual base circuit, only the two NOT gates of input `i`
can name the companion wire of input `i`. -/
theorem freeRootBaseCircuit_companion_private
    {N M : ℕ}
    (i : Fin N × Fin M)
    (g : Fin (11 + (N * M) * 2))
    (hmem : freeUnaryRootCompanion i ∈
      ((freeRootBaseCircuit N M).gate g).inputs ∪
        ((freeRootBaseCircuit N M).gate g).outputs) :
    g = freeRootGateCode N M (.inr (i, false)) ∨
      g = freeRootGateCode N M (.inr (i, true)) := by
  let gateCode := freeRootGateCode N M
  rcases htag : gateCode.symm g with old | ⟨j, slot⟩
  · have hg : g = gateCode (.inl old) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    rw [freeRootBaseCircuit_constant_gate,
      PureGate.mapWires_support] at hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    exact False.elim
      (freeUnaryRootCompanion_ne_constant i w hw.symm)
  · cases slot
    · have hg : g = gateCode (.inr (j, false)) := by
        simpa [htag] using
          (gateCode.apply_symm_apply g).symm
      subst g
      rw [freeRootBaseCircuit_root_gate] at hmem
      have hports : freeUnaryRootCompanion i =
          freeUnaryRootCompanion j ∨
        freeUnaryRootCompanion i = freeUnaryRoot j := by
        simpa [PureGate.inputs, PureGate.outputs] using hmem
      rcases hports with hsame | hroot
      · have hij := freeUnaryRootCompanion_injective hsame
        subst j
        exact Or.inl rfl
      · exact False.elim
          (freeUnaryRootCompanion_ne_root i j hroot)
    · have hg : g = gateCode (.inr (j, true)) := by
        simpa [htag] using
          (gateCode.apply_symm_apply g).symm
      subst g
      rw [freeRootBaseCircuit_companion_gate] at hmem
      have hports : freeUnaryRootCompanion i = freeUnaryRoot j ∨
          freeUnaryRootCompanion i =
            freeUnaryRootCompanion j := by
        simpa [PureGate.inputs, PureGate.outputs] using hmem
      rcases hports with hroot | hsame
      · exact False.elim
          (freeUnaryRootCompanion_ne_root i j hroot)
      · have hij := freeUnaryRootCompanion_injective hsame
        subst j
        exact Or.inr rfl

end FairDivision.FE.Hardness
