import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderCircuit

/-!
# Backward references in the unary-to-binary decoder

The three gate regions have explicit address arithmetic. Threshold
gates are first, exact-count gates follow in count/slot order, and each
binary output chain follows in bit/count order. Thus every reference in
the actual array is backward, including the duplicated source of an
identity OR gate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Threshold-prefix addresses retain their original ordinal. -/
theorem unaryDecoderThresholdGate_val
    {M : ℕ} (g : Fin (unaryDecoderThresholdGates M)) :
    (unaryDecoderThresholdGate g).val = g.val := by
  rfl

/-- Exact-count gates follow the threshold prefix in count-major,
slot-minor order. -/
theorem unaryDecoderExactGate_val
    {M : ℕ} (count : Fin (M + 1)) (slot : Fin 2) :
    (unaryDecoderExactGate count slot).val =
      unaryDecoderThresholdGates M + 2 * count.val + slot.val := by
  change unaryDecoderThresholdGates M + (slot.val + 2 * count.val) = _
  omega

/-- Output-chain gates follow all exact-count gates. -/
theorem unaryDecoderOutputGate_val
    {M : ℕ} (bit : Fin (Nat.size M))
    (count : Fin (M + 1)) :
    (unaryDecoderOutputGate bit count).val =
      unaryDecoderThresholdGates M + 2 * (M + 1) +
        (M + 1) * bit.val + count.val := by
  change (unaryDecoderThresholdGates M + (M + 1) * 2) +
    (count.val + (M + 1) * bit.val) = _
  omega

/-- Any threshold gate precedes any exact-count gate. -/
theorem unaryDecoder_threshold_before_exact
    {M : ℕ} (g : Fin (unaryDecoderThresholdGates M))
    (count : Fin (M + 1)) (slot : Fin 2) :
    (unaryDecoderThresholdGate g).val <
      (unaryDecoderExactGate count slot).val := by
  rw [unaryDecoderThresholdGate_val,
    unaryDecoderExactGate_val]
  omega

/-- Exact-count gate `0` precedes gate `1` at its count. -/
theorem unaryDecoder_exact_zero_before_one
    {M : ℕ} (count : Fin (M + 1)) :
    (unaryDecoderExactGate count 0).val <
      (unaryDecoderExactGate count 1).val := by
  rw [unaryDecoderExactGate_val,
    unaryDecoderExactGate_val]
  omega

/-- Every exact-count gate precedes every output-chain gate. -/
theorem unaryDecoder_exact_before_output
    {M : ℕ} (count : Fin (M + 1)) (slot : Fin 2)
    (bit : Fin (Nat.size M)) (r : Fin (M + 1)) :
    (unaryDecoderExactGate count slot).val <
      (unaryDecoderOutputGate bit r).val := by
  rw [unaryDecoderExactGate_val,
    unaryDecoderOutputGate_val]
  have hc := count.isLt
  have hs := slot.isLt
  omega

/-- A chain's preceding count gate occurs earlier than its next gate. -/
theorem unaryDecoder_output_previous
    {M : ℕ} (bit : Fin (Nat.size M))
    (a b : Fin (M + 1)) (hab : a.val < b.val) :
    (unaryDecoderOutputGate bit a).val <
      (unaryDecoderOutputGate bit b).val := by
  rw [unaryDecoderOutputGate_val,
    unaryDecoderOutputGate_val]
  omega

/-- The threshold prefix is exactly the old gate after reference
renaming through the ordinal-preserving prefix map. -/
theorem unaryDecoder_threshold_gate
    {M : ℕ} (hM : 2 ≤ M)
    (g : Fin (unaryDecoderThresholdGates M)) :
    (unaryDecoderCircuit M hM).gate
      (unaryDecoderThresholdGate g) =
      ((unaryThresholdCircuit M).gate g).mapRefs
        unaryDecoderThresholdGate := by
  simp [unaryDecoderCircuit,
    unaryDecoderThresholdGate]

/-- The complete decoder is a well-scoped finite Boolean circuit. -/
theorem unaryDecoderCircuit_wellScoped
    (M : ℕ) (hM : 2 ≤ M) :
    (unaryDecoderCircuit M hM).WellScoped := by
  intro gate
  rcases hGateIndex : (unaryDecoderGateCode M).symm gate with h | h
  · rcases hInnerIndex : h with t | pair
    · have hg : gate = unaryDecoderThresholdGate t := by
        simpa only [hGateIndex, hInnerIndex, unaryDecoderThresholdGate] using
          ((unaryDecoderGateCode M).apply_symm_apply gate).symm
      subst gate
      rw [unaryDecoder_threshold_gate]
      apply FairDivision.FE.BoolGate.mapRefs_wellScoped
      · intro a b hab
        simpa only [unaryDecoderThresholdGate_val] using hab
      · exact (unaryThresholdCircuit_wellScoped M) t
    · obtain ⟨count, slot⟩ := pair
      have hg : gate = unaryDecoderExactGate count slot := by
        simpa only [hGateIndex, hInnerIndex, unaryDecoderExactGate] using
          ((unaryDecoderGateCode M).apply_symm_apply gate).symm
      subst gate
      by_cases hslot : slot.val = 0
      · by_cases hlast : count.val = M
        · simp only [unaryDecoderCircuit, unaryDecoderExactGate,
            Equiv.symm_apply_apply, hslot, hlast, ↓reduceDIte, ↓reduceIte,
            FairDivision.FE.BoolGate.WellScoped]
        · simp only [unaryDecoderCircuit, unaryDecoderExactGate,
            Equiv.symm_apply_apply, hslot, hlast, ↓reduceDIte, ↓reduceIte,
            FairDivision.FE.BoolGate.WellScoped]
          exact unaryDecoder_threshold_before_exact
            (unaryThresholdBitGate
              (⟨M, by omega⟩ : Fin (M + 1))
              (⟨count.val + 1, by omega⟩ : Fin (M + 1)))
            count slot
      · have hs : slot = (1 : Fin 2) := by
          apply Fin.ext
          have hslt := slot.isLt
          omega
        subst slot
        simp only [unaryDecoderCircuit, unaryDecoderExactGate,
          Equiv.symm_apply_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte,
          FairDivision.FE.BoolGate.WellScoped]
        exact ⟨unaryDecoder_threshold_before_exact
            (unaryThresholdBitGate
              (⟨M, by omega⟩ : Fin (M + 1)) count)
            count 1,
          unaryDecoder_exact_zero_before_one count⟩
  · obtain ⟨bit, count⟩ := h
    have hg : gate = unaryDecoderOutputGate bit count := by
      simpa only [hGateIndex, unaryDecoderOutputGate] using
        ((unaryDecoderGateCode M).apply_symm_apply gate).symm
    subst gate
    by_cases hzero : count.val = 0
    · by_cases hbit : unaryDecoderCountBit hM count bit
      · simp only [unaryDecoderCircuit, unaryDecoderOutputGate,
          Equiv.symm_apply_apply, hzero, hbit, ↓reduceDIte, ↓reduceIte,
          FairDivision.FE.BoolGate.WellScoped]
        exact ⟨unaryDecoder_exact_before_output count 1 bit count,
          unaryDecoder_exact_before_output count 1 bit count⟩
      · have hCountZero : count = (0 : Fin (M + 1)) := Fin.ext hzero
        subst count
        simp [unaryDecoderCircuit, unaryDecoderOutputGate,
          Equiv.symm_apply_apply, hbit,
          FairDivision.FE.BoolGate.WellScoped]
    · have hprev :
          (⟨count.val - 1, by omega⟩ : Fin (M + 1)).val <
            count.val := Nat.sub_lt (Nat.pos_of_ne_zero hzero) (by decide)
      by_cases hbit : unaryDecoderCountBit hM count bit
      · simp only [unaryDecoderCircuit, unaryDecoderOutputGate,
          Equiv.symm_apply_apply, hzero, hbit, ↓reduceDIte, ↓reduceIte,
          FairDivision.FE.BoolGate.WellScoped]
        exact ⟨unaryDecoder_output_previous bit
            (⟨count.val - 1, by omega⟩ : Fin (M + 1))
            count hprev,
          unaryDecoder_exact_before_output count 1 bit count⟩
      · simp only [unaryDecoderCircuit, unaryDecoderOutputGate,
          Equiv.symm_apply_apply, hzero, hbit, ↓reduceDIte, ↓reduceIte,
          FairDivision.FE.BoolGate.WellScoped]
        have hp := unaryDecoder_output_previous bit
          (⟨count.val - 1, by omega⟩ : Fin (M + 1))
          count hprev
        exact ⟨hp, hp⟩

end FairDivision.FE.Hardness
