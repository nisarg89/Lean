import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedUnaryCircuit

/-!
# Backward references of the boundary-correction circuit

All four new gates per coordinate read only old gates or lower slots of
the same coordinate. The old circuit occupies an order-preserving
prefix. The complete Boolean circuit is therefore well scoped.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Old gates retain their address ordinal. -/
theorem unaryCorrectedOldGate_val
    {rawGates N : ℕ} (g : Fin rawGates) :
    (unaryCorrectedOldGate (N := N) g).val = g.val := by
  rfl

/-- A correction block is indexed by coordinate and then gate slot. -/
theorem unaryCorrectedBlockGate_val
    {rawGates N : ℕ} (i : Fin N) (slot : Fin 4) :
    (unaryCorrectedBlockGate (rawGates := rawGates) i slot).val =
      rawGates + 4 * i.val + slot.val := by
  change rawGates + (slot.val + 4 * i.val) = _
  omega

/-- Every old gate precedes every new correction gate. -/
theorem unaryCorrected_old_before_block
    {rawGates N : ℕ} (old : Fin rawGates)
    (i : Fin N) (slot : Fin 4) :
    (unaryCorrectedOldGate (N := N) old).val <
      (unaryCorrectedBlockGate (rawGates := rawGates) i slot).val := by
  rw [unaryCorrectedOldGate_val,
    unaryCorrectedBlockGate_val]
  omega

/-- Within one coordinate, lower slots precede higher slots. -/
theorem unaryCorrected_earlier_slot
    {rawGates N : ℕ} (i : Fin N)
    (a b : Fin 4) (hab : a.val < b.val) :
    (unaryCorrectedBlockGate (rawGates := rawGates) i a).val <
      (unaryCorrectedBlockGate (rawGates := rawGates) i b).val := by
  rw [unaryCorrectedBlockGate_val,
    unaryCorrectedBlockGate_val]
  omega

/-- Gate lookup in the old prefix is precisely reference-renamed
lookup in the raw unary-label circuit. -/
theorem StrongSpernerCircuit.unaryCorrected_old_gate
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (old : Fin C.unaryRawGates) :
    (C.unaryCorrectedLabelCircuit hM).gate
      (unaryCorrectedOldGate old) =
      ((C.unaryRawLabelCircuit hM).gate old).mapRefs
        unaryCorrectedOldGate := by
  simp [StrongSpernerCircuit.unaryCorrectedLabelCircuit,
    unaryCorrectedOldGate]
  rfl

/-- The complete corrected label circuit has only backward gate
references. -/
theorem StrongSpernerCircuit.unaryCorrected_wellScoped
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) :
    (C.unaryCorrectedLabelCircuit hM).WellScoped := by
  intro gate
  rcases hGateIndex : (unaryCorrectedGateCode C.unaryRawGates N).symm gate with old | pair
  · have hg : gate = unaryCorrectedOldGate old := by
      simpa only [hGateIndex, unaryCorrectedOldGate] using
        ((unaryCorrectedGateCode C.unaryRawGates N).apply_symm_apply gate).symm
    subst gate
    rw [C.unaryCorrected_old_gate hM]
    exact FairDivision.FE.BoolGate.mapRefs_wellScoped
      unaryCorrectedOldGate
      (fun a b hab => by
        simpa only [unaryCorrectedOldGate_val] using hab)
      old ((C.unaryRawLabelCircuit hM).gate old)
      (C.unaryRawLabelCircuit_wellScoped hM old)
  · obtain ⟨i, slot⟩ := pair
    have hg : gate = unaryCorrectedBlockGate i slot := by
      simpa only [hGateIndex, unaryCorrectedBlockGate] using
        ((unaryCorrectedGateCode C.unaryRawGates N).apply_symm_apply gate).symm
    subst gate
    have hslot := slot.isLt
    by_cases h0 : slot.val = 0
    · simp only [StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate, Equiv.symm_apply_apply,
        FairDivision.FE.BoolGate.WellScoped, h0, ↓reduceIte]
      exact ⟨unaryCorrected_old_before_block
          (FairDivision.FE.BoolCircuit.composeLeftGate
            (gb := gates)
            (finProdFinEquiv
              (i, unaryDecoderExactGate
                (⟨0, by omega⟩ : Fin (M + 1)) 1))) i slot,
        unaryCorrected_old_before_block
          (FairDivision.FE.BoolCircuit.composeLeftGate
            (gb := gates)
            (finProdFinEquiv
              (i, unaryDecoderExactGate
                (⟨1, by omega⟩ : Fin (M + 1)) 1))) i slot⟩
    by_cases h1 : slot.val = 1
    · simp only [StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate, Equiv.symm_apply_apply,
        FairDivision.FE.BoolGate.WellScoped, h0, h1, ↓reduceIte]
      exact unaryCorrected_old_before_block
        (FairDivision.FE.BoolCircuit.composeLeftGate
          (gb := gates)
          (finProdFinEquiv
            (i, unaryDecoderExactGate
              (⟨M, by omega⟩ : Fin (M + 1)) 1))) i slot
    by_cases h2 : slot.val = 2
    · simp only [StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate, Equiv.symm_apply_apply,
        FairDivision.FE.BoolGate.WellScoped, h0, h1, h2, ↓reduceIte]
      exact ⟨unaryCorrected_old_before_block
          ((C.unaryRawLabelCircuit hM).output i) i slot,
        unaryCorrected_earlier_slot i 1 slot (by omega)⟩
    · have h3 : slot = (3 : Fin 4) := by
        apply Fin.ext
        omega
      subst slot
      simp only [StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate, Equiv.symm_apply_apply,
        FairDivision.FE.BoolGate.WellScoped,
        h0, h1, h2, ↓reduceIte]
      exact ⟨unaryCorrected_earlier_slot i 0 3 (by decide),
        unaryCorrected_earlier_slot i 2 3 (by decide)⟩

end FairDivision.FE.Hardness
