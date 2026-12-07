import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedUnaryScope
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderMeaning

/-!
# Exact promised-label semantics of the corrected unary circuit

The four added gates implement the lower and upper boundary overrides
on the coordinate decoded from the original unary digits. Thus the
actual finite circuit computes the promised StrongSperner label, not
merely the raw source circuit's output.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The old raw-label prefix retains its exact gate values. -/
theorem StrongSpernerCircuit.unaryCorrected_old_eval
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (old : Fin C.unaryRawGates) :
    (C.unaryCorrectedLabelCircuit hM).evalGate bits
      (unaryCorrectedOldGate old) =
    (C.unaryRawLabelCircuit hM).evalGate bits old := by
  exact FairDivision.FE.BoolCircuit.evalGate_prefixExtension
    (C.unaryRawLabelCircuit hM)
    (C.unaryCorrectedLabelCircuit hM)
    unaryCorrectedOldGate
    (by
      intro a b hab
      change a.val < b.val
      exact hab)
    (C.unaryRawLabelCircuit_wellScoped hM)
    (C.unaryCorrected_old_gate hM) bits old

/-- An exact-count gate for coordinate `i` is true precisely when
that coordinate's unary block has the specified one-count. -/
theorem StrongSpernerCircuit.unaryCorrected_exact_eval
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (i : Fin N) (count : Fin (M + 1)) :
    (C.unaryCorrectedLabelCircuit hM).evalGate bits
      (C.unaryExactRef i count) =
    decide (count.val = unaryOneCount
      (fun j => pureBit (bits (finProdFinEquiv (i, j))))) := by
  unfold StrongSpernerCircuit.unaryExactRef
  erw [C.unaryCorrected_old_eval hM]
  erw [FairDivision.FE.BoolCircuit.compose_left_eval
    (parallelUnaryDecoder N M hM) C.circuit
    (parallelUnaryDecoder_wellScoped N M hM)]
  erw [parallelBoolCircuit_evalGate
    (unaryDecoderCircuit M hM)
    (unaryDecoderCircuit_wellScoped M hM) bits i]
  exact unaryDecoder_exact_count_eval hM
    (fun j => bits (finProdFinEquiv (i, j))) count

/-- The old output gate remains the raw label on the grid point
represented by the unary input. -/
theorem StrongSpernerCircuit.unaryCorrected_raw_eval
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (i : Fin N) :
    (C.unaryCorrectedLabelCircuit hM).evalGate bits
      (C.unaryRawRef hM i) =
    C.rawLabel (unaryBooleanPoint hM bits) i := by
  unfold StrongSpernerCircuit.unaryRawRef
  erw [C.unaryCorrected_old_eval hM]
  exact C.unaryRawLabelCircuit_eval hM bits i

/-- Two exact-count bits implement the lower-face test. -/
theorem unaryExactZeroOrOne_eq_lower
    (count : ℕ) :
    (decide (0 = count) || decide (1 = count)) =
      decide (count ≤ 1) := by
  by_cases h0 : count = 0
  · simp [h0]
  by_cases h1 : count = 1
  · simp [h1]
  have hlarge : ¬ count ≤ 1 := by omega
  have h0' : ¬ 0 = count := Ne.symm h0
  have h1' : ¬ 1 = count := Ne.symm h1
  simp [h0', h1', hlarge]

/-- The four real correction gates compute the boundary override
and agree with the promised StrongSperner label at every unary word. -/
theorem StrongSpernerCircuit.unaryCorrectedLabelCircuit_eval
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (bits : Fin (N * M) → Bool)
    (i : Fin N) :
    (C.unaryCorrectedLabelCircuit hM).eval bits i =
      (C.promisedLabel hM).label
        (unaryBooleanPoint hM bits) i := by
  let circuit := C.unaryCorrectedLabelCircuit hM
  let count := unaryOneCount
    (fun j => pureBit (bits (finProdFinEquiv (i, j))))
  let point := unaryBooleanPoint hM bits
  have hscope := C.unaryCorrected_wellScoped hM
  have hslot0 :
      circuit.evalGate bits (unaryCorrectedBlockGate i 0) =
        (decide (0 = count) || decide (1 = count)) := by
    have hGate : circuit.gate (unaryCorrectedBlockGate i 0) =
        .disj (C.unaryExactRef i (0 : Fin (M + 1)))
          (C.unaryExactRef i (⟨1, by omega⟩ : Fin (M + 1))) := by
      simp [circuit, StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate]
    have hBounds := hscope (unaryCorrectedBlockGate i 0)
    change (circuit.gate (unaryCorrectedBlockGate i 0)).WellScoped
      (unaryCorrectedBlockGate i 0) at hBounds
    simp only [hGate, FairDivision.FE.BoolGate.WellScoped] at hBounds
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hBounds.1, hBounds.2, ↓reduceDIte]
    erw [C.unaryCorrected_exact_eval hM bits i (0 : Fin (M + 1)),
      C.unaryCorrected_exact_eval hM bits i (⟨1, by omega⟩ : Fin (M + 1))]
    rfl
  have hslot1 :
      circuit.evalGate bits (unaryCorrectedBlockGate i 1) =
        !(decide (M = count)) := by
    have hGate : circuit.gate (unaryCorrectedBlockGate i 1) =
        .negate (C.unaryExactRef i (⟨M, by omega⟩ : Fin (M + 1))) := by
      simp [circuit, StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate]
    have hBounds := hscope (unaryCorrectedBlockGate i 1)
    change (circuit.gate (unaryCorrectedBlockGate i 1)).WellScoped
      (unaryCorrectedBlockGate i 1) at hBounds
    simp only [hGate, FairDivision.FE.BoolGate.WellScoped] at hBounds
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hBounds, ↓reduceDIte]
    erw [C.unaryCorrected_exact_eval hM bits i (⟨M, by omega⟩ : Fin (M + 1))]
  have hslot2 :
      circuit.evalGate bits (unaryCorrectedBlockGate i 2) =
        (C.rawLabel point i && !(decide (M = count))) := by
    have hGate : circuit.gate (unaryCorrectedBlockGate i 2) =
        .conj (C.unaryRawRef hM i) (unaryCorrectedBlockGate i 1) := by
      simp [circuit, StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate]
    have hBounds := hscope (unaryCorrectedBlockGate i 2)
    change (circuit.gate (unaryCorrectedBlockGate i 2)).WellScoped
      (unaryCorrectedBlockGate i 2) at hBounds
    simp only [hGate, FairDivision.FE.BoolGate.WellScoped] at hBounds
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hBounds.1, hBounds.2, ↓reduceDIte]
    erw [C.unaryCorrected_raw_eval hM bits i, hslot1]
  have hslot3 :
      circuit.evalGate bits (unaryCorrectedBlockGate i 3) =
        ((decide (0 = count) || decide (1 = count)) ||
          (C.rawLabel point i && !(decide (M = count)))) := by
    have hGate : circuit.gate (unaryCorrectedBlockGate i 3) =
        .disj (unaryCorrectedBlockGate i 0) (unaryCorrectedBlockGate i 2) := by
      simp [circuit, StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        unaryCorrectedBlockGate]
    have hBounds := hscope (unaryCorrectedBlockGate i 3)
    change (circuit.gate (unaryCorrectedBlockGate i 3)).WellScoped
      (unaryCorrectedBlockGate i 3) at hBounds
    simp only [hGate, FairDivision.FE.BoolGate.WellScoped] at hBounds
    rw [FairDivision.FE.BoolCircuit.evalGate, hGate]
    simp only [hBounds.1, hBounds.2, ↓reduceDIte]
    erw [hslot0, hslot2]
  have hlow : (point i).val = 0 ↔ count ≤ 1 := by
    exact unaryBooleanGridCoord_lower_iff hM
      (fun j => bits (finProdFinEquiv (i, j)))
  have hupp : (point i).val = M - 1 ↔ count = M := by
    exact unaryBooleanGridCoord_upper_iff hM
      (fun j => bits (finProdFinEquiv (i, j)))
  change circuit.evalGate bits (unaryCorrectedBlockGate i 3) = _
  erw [hslot3, unaryExactZeroOrOne_eq_lower]
  rw [C.promisedLabel_unaryBooleanPoint hM bits i]
  change (decide (count ≤ 1) ||
      (C.rawLabel point i && !decide (M = count))) =
    (if (point i).val = 0 then true
      else if (point i).val = M - 1 then false else C.rawLabel point i)
  by_cases hzero : (point i).val = 0
  · have hc : count ≤ 1 := hlow.mp hzero
    simp [hzero, hc]
  · have hc : ¬ count ≤ 1 := by
      intro h
      exact hzero (hlow.mpr h)
    by_cases hupper : (point i).val = M - 1
    · have hcm : count = M := hupp.mp hupper
      have hMnot : ¬ M ≤ 1 := by omega
      have hMpred : M - 1 ≠ 0 := by omega
      simp [hzero, hupper, hcm, hMnot, hMpred]
    · have hcm : count ≠ M := by
        intro h
        exact hupper (hupp.mpr h)
      simp [hzero, hupper, hc, hcm, Ne.symm hcm]

end FairDivision.FE.Hardness
