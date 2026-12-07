import ArithmeticPrograms.Rational.UniformRationalInstructionData
import ArithmeticPrograms.Rational.UniformRationalProgramRepresentation

/-! Exact actual table-gathering model for every rational instruction. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalInstructionFrame

open Complexity Std.Sat AIGRawBuilder RationalAIGMacros RationalCircuitProgram UniformNatTable
open UniformCompilerTemplate UniformFractionTemplate UniformRationalProgramTable
open FairDivision.FE

variable {K U W inputs cells N gs gp : ℕ}

theorem metadataField_le (z : Word) (hProgram : width (program z) ≤ W)
    (hInput : width (inputBank z) = W) (hCells : width (cellBank z) = W)
    (hCall : callReply z ≤ W) (i : ℕ) : field (pair z (List.replicate i true)) ≤ W := by
  have hScalar (j : ℕ) : scalar z j ≤ W :=
    (slot_le_width (program z) _).trans hProgram
  have hU : bitWidth z ≤ W := by
    simpa [bitWidth, UniformFractionRegisters.bitWidth, hInput] using slot_le_width (inputBank z) 0
  have hOperand (r c : ℕ) : operandField z r c ≤ W := by
    have hWidth : width (operandBank z r) = W := by
      unfold operandBank
      split_ifs <;> assumption
    simpa only [operandField, UniformFractionRegisters.field, hWidth] using
      slot_le_width (operandBank z r)
        (2 + UniformFractionRegisters.stride (operandBank z r) * operandIndex z r + c)
  simp only [field, pairFst_pair, pairSnd_pair, List.length_replicate]
  split_ifs <;> first | exact hU | exact hScalar _ | exact hCall | exact hOperand _ _

theorem prepared_slot (z : Word) (hGraph : width (graph z) = W)
    (hProgram : width (program z) ≤ W) (hInput : width (inputBank z) = W)
    (hCells : width (cellBank z) = W) (hCall : callReply z ≤ W)
    (i : ℕ) (hi : i < 5 + 3 * registerStride z) :
    slot (pairSnd (prepare z)) i = field (pair z (List.replicate i true)) := by
  simp only [prepare, pairSnd_pair]
  exact UniformNatTable.produce_slot _ _ _ z i hi
    (by simpa [hGraph] using metadataField_le z hProgram hInput hCells hCall i)

/-- One register's quotient/remainder offsets name its exact original row. -/
theorem prepared_operand (z : Word) (hGraph : width (graph z) = W)
    (hProgram : width (program z) ≤ W) (hInput : width (inputBank z) = W)
    (hCells : width (cellBank z) = W) (hCall : callReply z ≤ W)
    (hU : bitWidth z = U) (operand : ℕ) (hOperand : operand < 3) :
    dataRegister (U := U) (pairSnd (prepare z)) operand =
      UniformFractionRegisters.read (operandBank z operand) (operandIndex z operand) := by
  have hS : registerStride z = 1 + 2 * U := by simp [registerStride, hU]
  have hPosition (column : ℕ) (hc : column < 1 + 2 * U) :
      slot (pairSnd (prepare z)) (4 + operand * (1 + 2 * U) + column) =
        operandField z operand column := by
    rw [prepared_slot z hGraph hProgram hInput hCells hCall _ (by rw [hS]; nlinarith)]
    have hDiv : (operand * (1 + 2 * U) + column) / (1 + 2 * U) = operand := by
      rw [Nat.mul_comm operand, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc]
      omega
    have hMod : (operand * (1 + 2 * U) + column) % (1 + 2 * U) = column := by
      rw [Nat.add_comm, Nat.mul_comm operand, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hBody : 4 + operand * (1 + 2 * U) + column - 4 =
        operand * (1 + 2 * U) + column := by omega
    simp only [field, pairFst_pair, pairSnd_pair, List.length_replicate, hS,
      show 4 + operand * (1 + 2 * U) + column ≠ 0 by omega,
      show 4 + operand * (1 + 2 * U) + column ≠ 1 by omega,
      show 4 + operand * (1 + 2 * U) + column ≠ 2 by omega,
      show 4 + operand * (1 + 2 * U) + column ≠ 3 by omega,
      show 4 + operand * (1 + 2 * U) + column < 4 + 3 * (1 + 2 * U) by nlinarith,
      ite_false, ite_true, hBody, hDiv, hMod]
  have hNegative := hPosition 0 (by omega)
  have hNumerator : (fun i : Fin U => AIG.Fanin.ofRaw
      (slot (pairSnd (prepare z)) (4 + operand * (1 + 2 * U) + 1 + i.val))) =
      fun i => AIG.Fanin.ofRaw (operandField z operand (1 + i.val)) := by
    funext i
    exact congrArg AIG.Fanin.ofRaw (by simpa [Nat.add_assoc] using hPosition (1 + i.val) (by omega))
  have hDenominator : (fun i : Fin U => AIG.Fanin.ofRaw
      (slot (pairSnd (prepare z)) (4 + operand * (1 + 2 * U) + 1 + U + i.val))) =
      fun i => AIG.Fanin.ofRaw (operandField z operand (1 + U + i.val)) := by
    funext i
    exact congrArg AIG.Fanin.ofRaw (by simpa [Nat.add_assoc] using hPosition (1 + U + i.val) (by omega))
  simp only [Nat.add_zero] at hNegative
  simp only [dataRegister, UniformFractionRegisters.read, hNegative, hNumerator, hDenominator, operandField]

set_option maxHeartbeats 1300000 in
/-- The actual prepared data models the exact recorded instruction. The
recording relation identifies P/S calls as well as ordinary arithmetic. -/
theorem prepare_models (C : EOLCircuitPair N gs gp) (record : Record) (op : Op inputs cells)
    (hMatch : InstructionMatches C record op) (z : Word)
    (input : Fin inputs → FractionRegister U) (cell : Fin cells → FractionRegister U)
    (call : Wire)
    (hGraph : width (graph z) = W) (hProgram : width (program z) ≤ W)
    (hInputs : inputBank z = UniformFractionRegisters.encode W (List.ofFn input))
    (hCells : cellBank z = UniformFractionRegisters.encode W (List.ofFn cell))
    (hInputFit : UniformFractionRegisters.Fits W (List.ofFn input))
    (hCellFit : UniformFractionRegisters.Fits W (List.ofFn cell))
    (hCallValue : callReply z = call.val) (hCall : call.val ≤ W)
    (hRow : ∀ i < 11, scalar z i = record.scalar i) :
    UniformRationalInstructionData.Models op input cell call (pairSnd (prepare z)) := by
  have hIW : width (inputBank z) = W := by simp [hInputs, UniformFractionRegisters.encode]
  have hCW : width (cellBank z) = W := by simp [hCells, UniformFractionRegisters.encode]
  have hCallW : callReply z ≤ W := by simpa [hCallValue] using hCall
  have hUW : U ≤ W := hInputFit _ (by simp [UniformFractionRegisters.fields])
  have hU : bitWidth z = U := by
    simp [bitWidth, hInputs, UniformFractionRegisters.bitWidth, UniformFractionRegisters.encode,
      UniformFractionRegisters.fields, UniformNatTable.slot_encode, min_eq_left hUW]
  have hS : registerStride z = 1 + 2 * U := by simp [registerStride, hU]
  have hSlot (i : ℕ) (hi : i < 5 + 3 * (1 + 2 * U)) :=
    prepared_slot z hGraph hProgram hIW hCW hCallW i (by simpa [hS] using hi)
  have hOp : opcode z = record.opcode := by simpa [opcode, Record.scalar] using hRow 0 (by omega)
  have hLeft : scalar z 4 = record.left := by simpa [Record.scalar] using hRow 4 (by omega)
  have hRight : scalar z 5 = record.right := by simpa [Record.scalar] using hRow 5 (by omega)
  have hCondition : scalar z 6 = record.condition := by simpa [Record.scalar] using hRow 6 (by omega)
  have hReadInput (j : Fin inputs) : UniformFractionRegisters.read (inputBank z) j.val = input j := by
    simpa [hInputs] using UniformFractionRegisters.read_encode W (List.ofFn input) hInputFit ⟨j.val, by simpa using j.isLt⟩
  have hReadCell (j : Fin cells) : UniformFractionRegisters.read (cellBank z) j.val = cell j := by
    simpa [hCells] using UniformFractionRegisters.read_encode W (List.ofFn cell) hCellFit ⟨j.val, by simpa using j.isLt⟩
  have hOperand0 := prepared_operand z hGraph hProgram hIW hCW hCallW hU 0 (by decide)
  have hOperand1 := prepared_operand z hGraph hProgram hIW hCW hCallW hU 1 (by decide)
  have hOperand2 := prepared_operand z hGraph hProgram hIW hCW hCallW hU 2 (by decide)
  constructor
  · simpa [UniformCompilerTemplate.wordWidth, field, hU] using hSlot 0 (by omega)
  · rw [hSlot _ (by omega)]
    have hTag : record.opcode = UniformRationalInstructionData.tag op := by cases hMatch <;> rfl
    simp only [field, pairFst_pair, pairSnd_pair, List.length_replicate, hS, hOp,
      show 4 + 3 * (1 + 2 * U) ≠ 0 by omega, show 4 + 3 * (1 + 2 * U) ≠ 1 by omega,
      show 4 + 3 * (1 + 2 * U) ≠ 2 by omega, show 4 + 3 * (1 + 2 * U) ≠ 3 by omega,
      Nat.lt_irrefl, ite_false]
    exact hTag
  · cases hMatch <;>
      simp_all [UniformRationalInstructionData.Operands, Record.literal, Record.coordinate,
        Record.binary, Record.unary, Record.select, Record.pointerCall, Record.scalar,
        operandBank, operandIndex, coordinateTag, pointerTag, literalTag,
        addTag, subTag, mulTag, divTag, negateTag, maximumTag, minimumTag, leqTag, lessTag,
        equalTag, selectTag,
        dataCall, field, hSlot 1 (by omega), hSlot 2 (by omega), hSlot 3 (by omega)]

end FairDivision.Optimization.UniformRationalInstructionFrame
