import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicScalarValidity
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineDescriptorBoolCircuit
import Algorithms.Complexity.EndOfLine.Words.EndOfLineWordList
import Mathlib.Tactic

/-!
# Exact semantics of the actual canonical EOL source normalizer

A valid public scalar uses upstream RawCircuit.toCircuit and its existing
array/typed correctness theorem. Its ordered descriptor is normalized once
by DescriptorBoolCircuit and embedded into the literal fixed-stride table.
FE's prefix-extension theorem then transfers every gate value. Invalid
scalars have the same false output as the upstream optional evaluator.
Both full vector pointers therefore agree on every exact-width input word.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PublicSourceSemantics

open Complexity Complexity.CircuitCode Complexity.CircDesc
open GameTheory.Complexity.Backend
open PublicSourceTable PublicSourceScoped PublicSourceReaders PublicScalarValidity

abbrev Word := List Bool

/-- The upstream descriptor retains the literal raw gate list and flags. -/
def descriptor {N : ℕ} [NeZero N] (raw : RawCircuit) (hWell : raw.WellFormed N) :
    CircDesc N (raw.length - 1 + 1) := circuitToDesc (raw.toCircuit N hWell)

theorem descriptor_fields {N : ℕ} [NeZero N] (raw : RawCircuit) (hWell : raw.WellFormed N)
    (i : Fin (raw.length - 1 + 1)) :
    let j : Fin raw.length := ⟨i.val, by have h := List.length_pos_iff.mpr hWell.1; omega⟩
    let slot := descriptor raw hWell i
    slot.1 = (raw.get j).opBit ∧ slot.2.1.1.val = (raw.get j).input₀ ∧
      slot.2.1.2.val = (raw.get j).input₁ ∧ slot.2.2.1 = (raw.get j).negated₀ ∧
      slot.2.2.2 = (raw.get j).negated₁ := by
  have hLength := List.length_pos_iff.mpr hWell.1
  by_cases hInternal : i.val < raw.length - 1
  · simp [descriptor, circuitToDesc, RawCircuit.toCircuit, hInternal,
      encodeGate, RawGate.toGate, RawGate.opBit]
    all_goals cases (raw.get ⟨i.val, by omega⟩).op <;> rfl
  · have hLast : i.val = raw.length - 1 := by omega
    simp [descriptor, circuitToDesc, RawCircuit.toCircuit, hInternal, hLast,
      encodeGate, RawGate.toGate, RawGate.opBit]
    all_goals cases (raw.get ⟨raw.length - 1, by omega⟩).op <;> rfl

/-- Uniform block arithmetic for the unchanged literal physical addresses. -/
theorem block_coordinates (source : Word) (o : ℕ) (lo : ℕ) (hLo : lo < stride source) :
    PublicSourceTable.outputIndex source (blockBase source o + lo) = o ∧
      localOffset source (blockBase source o + lo) = lo := by
  have hStride := stride_positive source
  have hSubtract : blockBase source o + lo - (1 + PublicSourceTable.bits source) = o * stride source + lo := by
    unfold blockBase
    omega
  have hDiv : (o * stride source + lo) / stride source = o := by
    rw [Nat.mul_comm o (stride source), Nat.mul_add_div (stride_positive source),
      Nat.div_eq_of_lt hLo]
    all_goals omega
  have hMod : (o * stride source + lo) % stride source = lo := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hLo]
  simpa [PublicSourceTable.outputIndex, localOffset, hSubtract] using And.intro hDiv hMod

/-- Order-preserving placement of a normalized scalar into the shared-input,
fixed-stride physical gate table. -/
def embedding (source : Word) (o : Fin (PublicSourceTable.bits source))
    (s : ℕ) (hs : s ≤ source.length) (g : Fin (DescriptorBoolCircuit.count (PublicSourceTable.bits source) s)) :
    Fin (gateCount source) :=
  if hInput : g.val < PublicSourceTable.bits source then ⟨1 + g.val, by
    have hG : PublicSourceTable.bits source < gateCount source := by unfold gateCount; omega
    omega⟩
  else ⟨blockBase source o.val + (g.val - PublicSourceTable.bits source), by
    have hLast := outputAddress_lt source o
    have hBound : g.val - PublicSourceTable.bits source < 3 * source.length := by
      have h := g.isLt
      dsimp [DescriptorBoolCircuit.count] at h
      omega
    unfold outputAddress at hLast
    omega⟩

theorem embedding_order (source : Word) (o : Fin (PublicSourceTable.bits source))
    (s : ℕ) (hs : s ≤ source.length)
    (a b : Fin (DescriptorBoolCircuit.count (PublicSourceTable.bits source) s)) (hab : a.val < b.val) :
    (embedding source o s hs a).val < (embedding source o s hs b).val := by
  unfold embedding
  split_ifs <;> simp only [Fin.val_mk]
  all_goals
    try simp only [blockBase]
    omega

/-- Reference relocation commutes with placement of the normalized scalar. -/
theorem embedding_wire (source : Word) (o : Fin (PublicSourceTable.bits source))
    (s : ℕ) (hs : s ≤ source.length) (j reference : ℕ) (hj : j < s)
    (hRef : reference < PublicSourceTable.bits source + j) :
    (embedding source o s hs ⟨DescriptorBoolCircuit.wire (PublicSourceTable.bits source) reference,
      DescriptorBoolCircuit.wire_lt_count _ _ _ (by omega)⟩).val = referenceAddress source o.val j reference := by
  by_cases hInput : reference < PublicSourceTable.bits source
  · simp [DescriptorBoolCircuit.wire, embedding, referenceAddress, hInput]
  · have hMapped : ¬ PublicSourceTable.bits source + 3 * (reference - PublicSourceTable.bits source) + 2 <
        PublicSourceTable.bits source := by omega
    simp [DescriptorBoolCircuit.wire, embedding, referenceAddress, hInput, hRef, hMapped]
    omega

set_option maxHeartbeats 2000000 in
-- The exact transport checks finite dependent gate indices in all six constructor cases.
/-- The physical gate array literally contains the normalized descriptor;
its three-node operations and addresses, not just its output function, agree. -/
theorem embedding_gate (source : Word) (side : Bool) (o : Fin (PublicSourceTable.bits source))
    [NeZero (PublicSourceTable.bits source)] (raw : RawCircuit)
    (hCode : scalarCode (context source side o.val) = true :: raw.encode)
    (hWell : raw.WellFormed (PublicSourceTable.bits source))
    (hs : raw.length - 1 + 1 ≤ source.length)
    (g : Fin (DescriptorBoolCircuit.count (PublicSourceTable.bits source) (raw.length - 1 + 1))) :
    (PublicSourceScoped.circuit source side).gate (embedding source o _ hs g) =
      ((DescriptorBoolCircuit.circuit (descriptor raw hWell)
        (circuitToDesc_ordered (raw.toCircuit _ hWell)) (by omega)).gate g).mapRefs
          (embedding source o _ hs) := by
  have hLength := List.length_pos_iff.mpr hWell.1
  have hSize : raw.length - 1 + 1 = raw.length := by omega
  by_cases hInput : g.val < PublicSourceTable.bits source
  · have hPositive : 1 + g.val ≠ 0 := by omega
    have hAtInput : 1 + g.val ≤ PublicSourceTable.bits source := by omega
    simp [PublicSourceScoped.circuit, PublicSourceScoped.gate, rowTag, rowLeft, embedding,
      hInput, hPositive, hAtInput, DescriptorBoolCircuit.circuit, DescriptorBoolCircuit.gate, BoolGate.mapRefs]
  · let j : Fin (raw.length - 1 + 1) := ⟨(g.val - PublicSourceTable.bits source) / 3, by have h := g.isLt; dsimp [DescriptorBoolCircuit.count] at *; omega⟩
    have hLo : (g.val - PublicSourceTable.bits source) < 3 * source.length := by have h := g.isLt; dsimp [DescriptorBoolCircuit.count] at *; omega
    have hCoordinates := block_coordinates source o.val (g.val - PublicSourceTable.bits source) (by unfold stride; omega)
    have hContext : scalarContext source side (blockBase source o.val + (g.val - PublicSourceTable.bits source)) = context source side o.val := by
      simp [scalarContext, hCoordinates.1]
    have hGateContext : gateContext source side (blockBase source o.val + (g.val - PublicSourceTable.bits source)) =
        pair (context source side o.val)
          (List.replicate ((g.val - PublicSourceTable.bits source) / 3) true) := by
      simp only [gateContext, hContext, hCoordinates.2]
    have hCount : PublicSourceReaders.count (context source side o.val) = raw.length := count_of_scalarCode _ raw hCode
    have hJRaw : (g.val - PublicSourceTable.bits source) / 3 < raw.length := by
      have hJ := j.isLt
      change (g.val - PublicSourceTable.bits source) / 3 < raw.length - 1 + 1 at hJ
      omega
    have hFields := fields_of_scalarCode (context source side o.val) raw hCode
      ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩
    have hSlot := descriptor_fields raw hWell j
    dsimp only [j] at hSlot
    have hRefs := hWell.2 ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩
    have hBase : PublicSourceTable.bits source < blockBase source o.val + (g.val - PublicSourceTable.bits source) := by unfold blockBase; omega
    have hNotOutput : (g.val - PublicSourceTable.bits source) ≠ 3 * source.length := by omega
    have hActive : (g.val - PublicSourceTable.bits source) / 3 < raw.length := hJRaw
    have hPositive : blockBase source o.val + (g.val - PublicSourceTable.bits source) ≠ 0 := by omega
    have hFirstNotInput : ¬ PublicSourceTable.bits source + 3 * j.val < PublicSourceTable.bits source := by omega
    have hSecondNotInput : ¬ PublicSourceTable.bits source + 3 * j.val + 1 < PublicSourceTable.bits source := by omega
    dsimp only [j] at hFirstNotInput hSecondNotInput
    let left : Fin (DescriptorBoolCircuit.count (PublicSourceTable.bits source) (raw.length - 1 + 1)) :=
      ⟨DescriptorBoolCircuit.wire (PublicSourceTable.bits source)
        (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).input₀,
        DescriptorBoolCircuit.wire_lt_count _ _ _ (by
          have hRef := hRefs.1
          have hJ : (g.val - PublicSourceTable.bits source) / 3 < raw.length - 1 + 1 := j.isLt
          omega)⟩
    let right : Fin (DescriptorBoolCircuit.count (PublicSourceTable.bits source) (raw.length - 1 + 1)) :=
      ⟨DescriptorBoolCircuit.wire (PublicSourceTable.bits source)
        (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).input₁,
        DescriptorBoolCircuit.wire_lt_count _ _ _ (by
          have hRef := hRefs.2
          have hJ : (g.val - PublicSourceTable.bits source) / 3 < raw.length - 1 + 1 := j.isLt
          omega)⟩
    have hLeftPlace : (embedding source o _ hs left).val =
        referenceAddress source o.val ((g.val - PublicSourceTable.bits source) / 3)
          (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).input₀ :=
      embedding_wire source o _ hs j.val _ j.isLt hRefs.1
    have hRightPlace : (embedding source o _ hs right).val =
        referenceAddress source o.val ((g.val - PublicSourceTable.bits source) / 3)
          (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).input₁ :=
      embedding_wire source o _ hs j.val _ j.isLt hRefs.2
    let physicalLeft : Fin (gateCount source) :=
      ⟨referenceAddress source o.val ((g.val - PublicSourceTable.bits source) / 3)
        (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).input₀, by
          rw [← hLeftPlace]
          exact (embedding source o _ hs left).isLt⟩
    let physicalRight : Fin (gateCount source) :=
      ⟨referenceAddress source o.val ((g.val - PublicSourceTable.bits source) / 3)
        (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).input₁, by
          rw [← hRightPlace]
          exact (embedding source o _ hs right).isLt⟩
    have hLeftEq : physicalLeft = embedding source o _ hs left := Fin.ext hLeftPlace.symm
    have hRightEq : physicalRight = embedding source o _ hs right := Fin.ext hRightPlace.symm
    let first : Fin (DescriptorBoolCircuit.count (PublicSourceTable.bits source) (raw.length - 1 + 1)) :=
      ⟨PublicSourceTable.bits source + 3 * ((g.val - PublicSourceTable.bits source) / 3), by
        have hJ : (g.val - PublicSourceTable.bits source) / 3 < raw.length - 1 + 1 := j.isLt
        dsimp [DescriptorBoolCircuit.count]
        omega⟩
    let second : Fin (DescriptorBoolCircuit.count (PublicSourceTable.bits source) (raw.length - 1 + 1)) :=
      ⟨PublicSourceTable.bits source + 3 * ((g.val - PublicSourceTable.bits source) / 3) + 1, by
        have hJ : (g.val - PublicSourceTable.bits source) / 3 < raw.length - 1 + 1 := j.isLt
        dsimp [DescriptorBoolCircuit.count]
        omega⟩
    have hFirstPlace : (embedding source o _ hs first).val =
        blockBase source o.val + 3 * ((g.val - PublicSourceTable.bits source) / 3) := by
      simp only [embedding, first, hFirstNotInput, ↓reduceDIte, Fin.val_mk]
      omega
    have hSecondPlace : (embedding source o _ hs second).val =
        blockBase source o.val + 3 * ((g.val - PublicSourceTable.bits source) / 3) + 1 := by
      simp only [embedding, second, hSecondNotInput, ↓reduceDIte, Fin.val_mk]
      omega
    let physicalFirst : Fin (gateCount source) :=
      ⟨blockBase source o.val + 3 * ((g.val - PublicSourceTable.bits source) / 3), by
        rw [← hFirstPlace]
        exact (embedding source o _ hs first).isLt⟩
    let physicalSecond : Fin (gateCount source) :=
      ⟨blockBase source o.val + 3 * ((g.val - PublicSourceTable.bits source) / 3) + 1, by
        rw [← hSecondPlace]
        exact (embedding source o _ hs second).isLt⟩
    have hFirstEq : physicalFirst = embedding source o _ hs first := Fin.ext hFirstPlace.symm
    have hSecondEq : physicalSecond = embedding source o _ hs second := Fin.ext hSecondPlace.symm
    have hModCases : (g.val - PublicSourceTable.bits source) % 3 = 0 ∨ (g.val - PublicSourceTable.bits source) % 3 = 1 ∨ (g.val - PublicSourceTable.bits source) % 3 = 2 := by omega
    rcases hModCases with hFirst | hSecond | hThird
    all_goals
      simp only [PublicSourceScoped.circuit, PublicSourceScoped.gate, embedding, hInput,
        ↓reduceDIte, DescriptorBoolCircuit.circuit, DescriptorBoolCircuit.gate]
      simp only [rowTag, rowLeft, rowRight, hCoordinates.1, hCoordinates.2, hContext, hGateContext,
        hCount, hNotOutput, hActive, hBase, not_le_of_gt hBase, hPositive,
        if_false, if_true]
      simp only [hFields.1, hFields.2.1, hFields.2.2.1, hFields.2.2.2.1, hFields.2.2.2.2,
        hSlot.1, hSlot.2.1, hSlot.2.2.1, hSlot.2.2.2.1, hSlot.2.2.2.2, BoolGate.mapRefs]
    · by_cases hNeg : (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).negated₀ = true
      · simp only [hFirst, hNeg, hLo, Nat.reduceEqDiff, eq_self_iff_true,
          ↓reduceDIte, ↓reduceIte, true_and, and_true, false_and, and_false,
          true_or, or_true, false_or, or_false, BoolGate.mapRefs]
        exact congrArg (@BoolGate.negate (PublicSourceTable.bits source) (gateCount source)) hLeftEq
      · simp only [hFirst, hNeg, hLo, Nat.reduceEqDiff, eq_self_iff_true,
          ↓reduceDIte, ↓reduceIte, true_and, and_true, false_and, and_false,
          true_or, or_true, false_or, or_false, BoolGate.mapRefs]
        exact congrArg₂ (@BoolGate.conj (PublicSourceTable.bits source) (gateCount source)) hLeftEq hLeftEq
    · by_cases hNeg : (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).negated₁ = true
      · simp only [hSecond, hNeg, hLo, Nat.reduceEqDiff, eq_self_iff_true,
          ↓reduceDIte, ↓reduceIte, true_and, and_true, false_and, and_false,
          true_or, or_true, false_or, or_false, BoolGate.mapRefs]
        exact congrArg (@BoolGate.negate (PublicSourceTable.bits source) (gateCount source)) hRightEq
      · simp only [hSecond, hNeg, hLo, Nat.reduceEqDiff, eq_self_iff_true,
          ↓reduceDIte, ↓reduceIte, true_and, and_true, false_and, and_false,
          true_or, or_true, false_or, or_false, BoolGate.mapRefs]
        exact congrArg₂ (@BoolGate.conj (PublicSourceTable.bits source) (gateCount source)) hRightEq hRightEq
    · by_cases hAnd : (raw.get ⟨(g.val - PublicSourceTable.bits source) / 3, hJRaw⟩).opBit = true
      · simp only [hThird, hAnd, hLo, Nat.reduceEqDiff, eq_self_iff_true,
          ↓reduceDIte, ↓reduceIte, true_and, and_true, false_and, and_false,
          true_or, or_true, false_or, or_false, BoolGate.mapRefs]
        exact congrArg₂ (@BoolGate.conj (PublicSourceTable.bits source) (gateCount source)) hFirstEq hSecondEq
      · simp only [hThird, hAnd, hLo, Nat.reduceEqDiff, eq_self_iff_true,
          ↓reduceDIte, ↓reduceIte, true_and, and_true, false_and, and_false,
          true_or, or_true, false_or, or_false, BoolGate.mapRefs]
        exact congrArg₂ (@BoolGate.disj (PublicSourceTable.bits source) (gateCount source)) hFirstEq hSecondEq

/-- Every normalized scalar output has exactly the canonical optional raw
semantics, including malformed scalar words whose output is false. -/
theorem scalar_eval (source : Word) (side : Bool) (o : Fin (PublicSourceTable.bits source))
    (x : Fin (PublicSourceTable.bits source) → Bool) :
    (PublicSourceScoped.circuit source side).eval x o =
      (evalFamilyCode (scalarCode (context source side o.val)) (List.ofFn x)).getD false := by
  have hN : 0 < PublicSourceTable.bits source := by have h := o.isLt; omega
  letI : NeZero (PublicSourceTable.bits source) := ⟨ne_of_gt hN⟩
  let z := context source side o.val
  have hBits : PublicSourceReaders.bits z = PublicSourceTable.bits source := by simp [z, context, PublicSourceReaders.bits, input, PublicSourceTable.bits]
  have hOutCoordinates := block_coordinates source o.val (3 * source.length) (by unfold stride; omega)
  have hOutContext : scalarContext source side (outputAddress source o.val) = z := by
    simp [outputAddress, scalarContext, hOutCoordinates.1, z]
  have hOutputIndex : PublicSourceTable.outputIndex source (outputAddress source o.val) =
      o.val := hOutCoordinates.1
  have hOutputOffset : localOffset source (outputAddress source o.val) =
      3 * source.length := hOutCoordinates.2
  have hOutputBeyond : PublicSourceTable.bits source < outputAddress source o.val := by
    unfold outputAddress blockBase
    omega
  have hOutputNeZero : outputAddress source o.val ≠ 0 := by omega
  by_cases hValid : ValidScalar z
  · obtain ⟨_, raw, hCode, hWell⟩ := (validScalar_iff z).mp hValid
    rw [hBits] at hWell
    have hLength := List.length_pos_iff.mpr hWell.1
    have hs : raw.length - 1 + 1 ≤ source.length := by
      have hBound := count_context_le source side o.val
      rw [count_of_scalarCode z raw hCode] at hBound
      omega
    let d := descriptor raw hWell
    let dOrder : Ordered d := by
      change Ordered (circuitToDesc (raw.toCircuit _ hWell))
      exact circuitToDesc_ordered (raw.toCircuit _ hWell)
    let localCircuit := DescriptorBoolCircuit.circuit d dOrder (by omega)
    have hEmbedded := BoolCircuit.evalGate_prefixExtension localCircuit (PublicSourceScoped.circuit source side)
      (embedding source o _ hs) (embedding_order source o _ hs)
      (DescriptorBoolCircuit.wellScoped d dOrder (by omega))
      (embedding_gate source side o raw hCode hWell hs) x (localCircuit.output 0)
    have hLast : (PublicSourceScoped.circuit source side).eval x o =
        localCircuit.eval x 0 := by
      have hCount := count_of_scalarCode z raw hCode
      have hLocalOutput : (localCircuit.output 0).val =
          PublicSourceTable.bits source + 3 * (raw.length - 1 + 1) - 1 := rfl
      have hNotInput : ¬ PublicSourceTable.bits source + 3 * (raw.length - 1 + 1) - 1 <
          PublicSourceTable.bits source := by omega
      have hPlacement : (embedding source o _ hs (localCircuit.output 0)).val =
          blockBase source o.val + 3 * (raw.length - 1) + 2 := by
        simp only [embedding, hLocalOutput, hNotInput, ↓reduceDIte, Fin.val_mk]
        omega
      have hRef : rowLeft source side (outputAddress source o.val) =
          (embedding source o _ hs (localCircuit.output 0)).val := by
        rw [hPlacement]
        simp only [rowLeft, hOutputNeZero, not_le_of_gt hOutputBeyond, hOutputIndex,
          hOutputOffset, hOutContext, hValid, hCount, if_false, if_true]
      have hTag : rowTag source side (outputAddress source o.val) = 3 := by
        simp [rowTag, hOutputNeZero, not_le_of_gt hOutputBeyond, hOutputOffset,
          hOutContext, hValid]
      have hRight : rowRight source side (outputAddress source o.val) = rowLeft source side (outputAddress source o.val) := by
        simp [rowRight, hTag, hOutputOffset]
      have hLeftGuard := rowLeft_lt source side _ (Or.inr (Or.inl hTag))
      have hRightGuard := rowRight_lt source side _ (Or.inl hTag)
      have hEmbeddedGuard : (embedding source o _ hs (localCircuit.output 0)).val <
          outputAddress source o.val := by
        rw [← hRef]
        exact hLeftGuard
      have hLeftIndex :
          (⟨rowLeft source side (outputAddress source o.val),
            hLeftGuard.trans (outputAddress_lt source o)⟩ : Fin (gateCount source)) =
            embedding source o _ hs (localCircuit.output 0) := Fin.ext hRef
      have hRightIndex :
          (⟨rowRight source side (outputAddress source o.val),
            hRightGuard.trans (outputAddress_lt source o)⟩ : Fin (gateCount source)) =
            embedding source o _ hs (localCircuit.output 0) := Fin.ext (hRight.trans hRef)
      change (PublicSourceScoped.circuit source side).evalGate x
        ⟨outputAddress source o.val, outputAddress_lt source o⟩ =
          localCircuit.evalGate x (localCircuit.output 0)
      calc
        _ = (PublicSourceScoped.circuit source side).evalGate x
            (embedding source o _ hs (localCircuit.output 0)) := by
          rw [BoolCircuit.evalGate]
          simp [PublicSourceScoped.circuit, PublicSourceScoped.gate, hTag,
            hLeftGuard, hRightGuard, hLeftIndex, hRightIndex, hEmbeddedGuard]
        _ = _ := hEmbedded
    rw [hLast]
    change (DescriptorBoolCircuit.circuit d dOrder (by omega)).eval x 0 = _
    rw [DescriptorBoolCircuit.eval_eq]
    change _ = (evalFamilyCode (scalarCode z) (List.ofFn x)).getD false
    have hNative := congrFun (circuit_eval_eq_eval (raw.toCircuit (PublicSourceTable.bits source) hWell)) x
    have hRaw : raw.eval? (List.ofFn x) =
        some ((raw.toCircuit (PublicSourceTable.bits source) hWell).eval x 0) :=
      RawCircuit.eval?_toCircuit (PublicSourceTable.bits source) raw hWell x
    have hNonempty : List.ofFn x ≠ [] := by
      intro hNil
      have hZero := List.ofFn_eq_nil_iff.mp hNil
      omega
    have hVertex : (List.ofFn x).isEmpty = false := List.isEmpty_eq_false_iff.mpr hNonempty
    have hDecode : RawCircuit.decode? raw.encode = some raw := (RawCircuit.decode?_eq_some_iff _ _).mpr rfl
    simp only [hCode, evalFamilyCode, hVertex, Bool.false_eq_true, if_false,
      evalCode, List.length_ofFn, if_true, hDecode]
    change _ = (raw.eval? (List.ofFn x)).getD false
    rw [hRaw]
    simpa only [Option.getD_some, d, descriptor] using hNative.symm
  · have hTag : rowTag source side (outputAddress source o.val) = 1 := by
      simp [rowTag, hOutputNeZero, not_le_of_gt hOutputBeyond, hOutputOffset,
        hOutContext, hValid]
    have hFalse : (PublicSourceScoped.circuit source side).eval x o = false := by
      change (PublicSourceScoped.circuit source side).evalGate x
        ⟨outputAddress source o.val, outputAddress_lt source o⟩ = false
      rw [BoolCircuit.evalGate]
      simp [PublicSourceScoped.circuit, PublicSourceScoped.gate, hTag]
    rw [hFalse]
    exact (rejected_scalar_default z (List.ofFn x) (by simp [hBits]) (by simpa [hBits] using hN) hValid).symm

/-- Both total vector pointers agree on every exact-width Boolean word. -/
theorem vector_eval (source : Word) (side : Bool) (x : Fin (PublicSourceTable.bits source) → Bool) :
    List.ofFn ((PublicSourceScoped.circuit source side).eval x) =
      evaluateCircuitVector (if side then pairSnd (pairSnd source) else pairFst (pairSnd source)) (List.ofFn x) := by
  apply List.ext_getElem
  · simp [evaluateCircuitVector]
  · intro i hi hj
    have hI : i < PublicSourceTable.bits source := by simpa using hi
    simpa [evaluateCircuitVector, scalarCode_context] using scalar_eval source side ⟨i, hI⟩ x

/-- Canonical predecessor pointer agreement, without a source promise. -/
theorem predecessor_eval (source : Word) (x : Fin (PublicSourceTable.bits source) → Bool) :
    eolWordToList ((PublicSourceScoped.circuits source).predecessorFun x) =
      endOfLinePredecessor source (eolWordToList x) :=
  vector_eval source false x

/-- Canonical successor pointer agreement, without a source promise. -/
theorem successor_eval (source : Word) (x : Fin (PublicSourceTable.bits source) → Bool) :
    eolWordToList ((PublicSourceScoped.circuits source).successorFun x) =
      endOfLineSuccessor source (eolWordToList x) :=
  vector_eval source true x

end PublicSourceSemantics
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
