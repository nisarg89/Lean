import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramRecordedAndFold
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformFoldObservation

/-!
# Exact typed agreement of the actual conjunction-fold source writer

This identifies every actual Boolean-select instruction, its own literal
false operand, and the real designated output of the shared Program.

-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable UniformRationalPostorder
open UniformRationalExpressionBuilders
open Complexity
open FairDivision.FE

variable {N gs gp inputs : ℕ}
variable (C : EOLCircuitPair N gs gp)

def andFoldTail («prefix» : Word → Word) (count : Word → ℕ) (z : Word) : Word :=
  UniformNatTable.produce (andFoldWidth «prefix» count) (andFoldCount «prefix» count) (andFoldValue «prefix» count) z

private theorem and_slot («prefix» : Word → Word) (count : Word → ℕ) (z : Word) (i : ℕ)
    (hi : i < andFoldCount «prefix» count z) :
    UniformNatTable.slot (andFoldTail «prefix» count z) i = andFoldValue «prefix» count (pair z (List.replicate i true)) :=
  UniformNatTable.produce_slot _ _ _ z i hi (andFoldValue_le_width «prefix» count z i hi)

@[simp] theorem andFoldTail_inputs («prefix» : Word → Word) (count : Word → ℕ) (z : Word) :
    UniformRationalProgramTable.inputs (andFoldTail «prefix» count z) =
      UniformRationalProgramTable.inputs («prefix» z) := by
  simpa [UniformRationalProgramTable.inputs, andFoldValue] using and_slot «prefix» count z 0 (by unfold andFoldCount; omega)
@[simp] theorem andFoldTail_maxArity («prefix» : Word → Word) (count : Word → ℕ) (z : Word) :
    maxArity (andFoldTail «prefix» count z) = maxArity («prefix» z) := by
  simpa [maxArity, andFoldValue] using and_slot «prefix» count z 1 (by unfold andFoldCount; omega)
@[simp] theorem andFoldTail_cells («prefix» : Word → Word) (count : Word → ℕ) (z : Word) :
    cells (andFoldTail «prefix» count z) = cells («prefix» z) + 1 + 2 * count z := by
  simpa [cells, andFoldValue] using and_slot «prefix» count z 2 (by unfold andFoldCount; omega)
@[simp] theorem andFoldTail_outputs («prefix» : Word → Word) (count : Word → ℕ) (z : Word) :
    outputs (andFoldTail «prefix» count z) = 1 := by
  simpa [outputs, andFoldValue] using and_slot «prefix» count z 3 (by unfold andFoldCount; omega)
@[simp] theorem andFoldTail_outputRef («prefix» : Word → Word) (count : Word → ℕ) (z : Word) :
    outputRef (andFoldTail «prefix» count z) 0 = cells («prefix» z) + 2 * count z := by
  simpa [outputRef, andFoldValue] using and_slot «prefix» count z 4 (by unfold andFoldCount; omega)

private theorem andFoldTail_field («prefix» : Word → Word) (count : Word → ℕ) (z : Word)
    (row fld : ℕ) (hr : row < cells («prefix» z) + 1 + 2 * count z) (hf : fld < rowWidth («prefix» z)) :
    recordField (andFoldTail «prefix» count z) row fld =
      if row < cells («prefix» z) then recordField («prefix» z) row fld
      else if row = cells («prefix» z) then
        literalRule (fun _ => 0) (fun _ => 1) (fun _ => 1) (pair z (List.replicate fld true))
      else if (row - cells («prefix» z) - 1) % 2 = 0 then
        literalRule (fun _ => 0) (fun _ => 0) (fun _ => 1) (pair z (List.replicate fld true))
      else
        let t := (row - cells («prefix» z) - 1) / 2
        selectScalar (outputRef («prefix» z) (count z - 1 - t))
          (cells («prefix» z) + 2 * t) (cells («prefix» z) + 2 * t + 1) fld := by
  let w := rowWidth («prefix» z)
  have hw : 0 < w := by omega
  have hSlot := and_slot «prefix» count z (5 + w * row + fld)
    (by unfold andFoldCount; change 5 + w * row + fld < 5 + w * _; nlinarith)
  have hDiv : (w * row + fld) / rowWidth («prefix» z) = row := by
    change (w * row + fld) / w = row
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hf]
    omega
  have hMod : (w * row + fld) % rowWidth («prefix» z) = fld := by
    change (w * row + fld) % w = fld
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
  have hSub : 5 + w * row + fld - 5 = w * row + fld := by omega
  have hWidth : rowWidth (andFoldTail «prefix» count z) = w := by
    simp only [w, rowWidth, andFoldTail_maxArity]
  simp only [recordField, andFoldTail_outputs, hWidth, show (4 : ℕ) + 1 = 5 by decide]
  simpa (disch := omega) only [andFoldValue, recordField, pairFst_pair, pairSnd_pair, List.length_replicate,
    hSub, hDiv, hMod, if_pos, if_neg, ite_true, ite_false] using hSlot

theorem andFoldTail_old («prefix» : Word → Word) (count : Word → ℕ) (z : Word) (row fld : ℕ)
    (hr : row < cells («prefix» z)) (hf : fld < rowWidth («prefix» z)) :
    recordField (andFoldTail «prefix» count z) row fld = recordField («prefix» z) row fld := by
  rw [andFoldTail_field «prefix» count z row fld (by omega) hf, if_pos hr]

private theorem literalScalar_field (q : ℚ) (A i : ℕ) (hi : i < 11 + A) (z : Word) :
    literalRule (fun _ => if q.num < 0 then 1 else 0) (fun _ => q.num.natAbs) (fun _ => q.den)
      (pair z (List.replicate i true)) = (Record.literal q).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [literalRule, Record.literal, Record.field, Record.scalar, literalTag]
  · simp [literalRule, Record.literal, Record.field, h, hi,
      show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]

private theorem selectScalar_field (c a b A i : ℕ) (hi : i < 11 + A) :
    selectScalar c a b i = (Record.select c a b).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [selectScalar, Record.select, Record.field, Record.scalar, selectTag]
  · simp [selectScalar, Record.select, Record.field, h, hi,
      show i ≠ 0 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega]

theorem andFoldTail_seed («prefix» : Word → Word) (count : Word → ℕ) (z : Word) (fld : ℕ)
    (hf : fld < rowWidth («prefix» z)) :
    recordField (andFoldTail «prefix» count z) (cells («prefix» z)) fld = (Record.literal 1).field (maxArity («prefix» z)) fld := by
  rw [andFoldTail_field «prefix» count z _ fld (by omega) hf]
  simpa using (literalScalar_field 1 (maxArity («prefix» z)) fld hf z)

theorem andFoldTail_zero («prefix» : Word → Word) (count : Word → ℕ) (z : Word) (t fld : ℕ)
    (ht : t < count z) (hf : fld < rowWidth («prefix» z)) :
    recordField (andFoldTail «prefix» count z) (cells («prefix» z) + 1 + 2 * t) fld =
      (Record.literal 0).field (maxArity («prefix» z)) fld := by
  rw [andFoldTail_field «prefix» count z _ fld (by omega) hf]
  have hOffset : cells («prefix» z) + 1 + 2 * t - cells («prefix» z) - 1 = 2 * t := by omega
  have hLiteral := literalScalar_field 0 (maxArity («prefix» z)) fld hf z
  norm_num at hLiteral
  simpa (disch := omega) only [hOffset, Nat.mul_mod_right, if_pos, if_neg, ite_true, ite_false] using hLiteral

theorem andFoldTail_select («prefix» : Word → Word) (count : Word → ℕ) (z : Word) (t fld : ℕ)
    (ht : t < count z) (hf : fld < rowWidth («prefix» z)) :
    recordField (andFoldTail «prefix» count z) (cells («prefix» z) + 2 + 2 * t) fld =
      (Record.select (outputRef («prefix» z) (count z - 1 - t)) (cells («prefix» z) + 2 * t)
        (cells («prefix» z) + 2 * t + 1)).field (maxArity («prefix» z)) fld := by
  rw [andFoldTail_field «prefix» count z _ fld (by omega) hf]
  have hOffset : cells («prefix» z) + 2 + 2 * t - cells («prefix» z) - 1 = 2 * t + 1 := by omega
  have hRound : (2 * t + 1) / 2 = t := by omega
  simpa (disch := omega) only [hOffset, hRound, if_pos, if_neg, ite_true, ite_false] using
    (selectScalar_field _ _ _ (maxArity («prefix» z)) fld hf)

/-- Complete exact code/output agreement for the actual all-coordinate
conjunction emitter, including its real two-node steps. -/
def andFold_describes (n A count : Word → ℕ) (args : Word → Word) (z : Word)
    (hn : n z = inputs) (hA : A z = N) (k : ℕ) (hc : count z = k)
    (actualArgs : Fin k → Expression inputs)
    (hArgs : ∀ i : Fin k, Describes C (actualArgs i).compile (child args z i.val)) :
    Describes C (Expression.compile (FieldProgram.allList (List.ofFn actualArgs)))
      (UniformRationalExpressionBuilders.andFold n A count args z) := by
  let packed (i : Fin k) : Recorded C inputs := ⟨actualArgs i, (hArgs i).recording⟩
  let xs := List.ofFn packed
  let p := UniformRationalPostorder.collect args n A count
  let collected := Fragment.collect k (fun i => (actualArgs i).compile)
  let hp : Describes C collected (p z) :=
    Describes.collect C k (fun i => (actualArgs i).compile) args n A count z hn hA hc hArgs
  have hLength : xs.length = k := List.length_ofFn
  have hPrefixCells : collected.cells = Recorded.inputCells C xs :=
    Recorded.collect_cells_ofFn C packed
  have hpCells : cells (p z) = Recorded.inputCells C xs := hp.cells_eq.trans hPrefixCells
  have hpCode : List.ofFn hp.recording.code = Recorded.inputCode C xs := by
    change List.ofFn (Describes.collect C k (fun i => (actualArgs i).compile) args n A count z hn hA hc hArgs).recording.code = _
    rw [collect_recording]
    exact Recorded.collect_record_list C k packed
  have hpOutputList : List.ofFn (fun j => (collected.program.output j).val) = Recorded.inputRefs C xs :=
    Recorded.collect_output_list C k packed
  have hpOutput (i : Fin k) : outputRef (p z) i.val = (Recorded.inputRefs C xs).getD i.val 0 := by
    rw [← hpOutputList, List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]
    exact hp.output_eq i
  have hExpr : (Recorded.andFold C xs).expression = FieldProgram.allList (List.ofFn actualArgs) := by
    rw [Recorded.expression_andFold]
    change FieldProgram.allList (List.map Recorded.expression (List.ofFn packed)) = _
    rw [List.map_ofFn]
    rfl
  have h : Describes C (Recorded.andFold C xs).expression.compile (andFoldTail p count z) := by
    refine {
      recording := (Recorded.andFold C xs).recording
      inputs_eq := (andFoldTail_inputs p count z).trans hp.inputs_eq
      arity_eq := (andFoldTail_maxArity p count z).trans hp.arity_eq
      cells_eq := ?_
      outputs_eq := andFoldTail_outputs p count z
      output_eq := ?_
      code_eq := ?_ }
    · rw [andFoldTail_cells, hpCells, hc]
      change Recorded.inputCells C xs + 1 + 2 * k = Recorded.cells C (Recorded.andFold C xs)
      rw [Recorded.cells_andFold, hLength]
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      change outputRef (andFoldTail p count z) 0 = _
      rw [andFoldTail_outputRef, hpCells, hc]
      change Recorded.inputCells C xs + 2 * k = Recorded.output C (Recorded.andFold C xs)
      rw [Recorded.output_andFold, hLength]
    · intro row fld hFld
      let S := Recorded.inputCells C xs
      have hWidth : fld < rowWidth (p z) := by simpa only [hp.rowWidth C] using hFld
      by_cases hOld : row.val < S
      · rw [andFoldTail_old p count z row.val fld (by simpa only [hpCells] using hOld) hWidth]
        have hr : row.val < collected.cells := by rwa [hPrefixCells]
        rw [hp.code_eq ⟨row.val, hr⟩ fld hFld]
        have hRecord : hp.recording.code ⟨row.val, hr⟩ =
            (Recorded.inputCode C xs).getD row.val (Record.literal 0) := by
          rw [← hpCode, List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_ofFn]
        rw [hRecord, Recorded.andFold_record_old C xs row.val hOld,
          Recorded.prefix_record_getD C xs row.val hOld]
      · by_cases hSeed : row.val = S
        · have hRow : row = ⟨S, by
                change S < Recorded.cells C (Recorded.andFold C xs)
                rw [Recorded.cells_andFold]
                dsimp [S]
                omega⟩ := Fin.ext hSeed
          rw [hRow, Recorded.andFold_record_seed C xs]
          have hLiteral := andFoldTail_seed p count z fld hWidth
          simpa only [hpCells, hp.arity_eq] using hLiteral
        · let t := (row.val - S - 1) / 2
          have ht : t < xs.length := by
            have hBound := row.isLt
            change row.val < Recorded.cells C (Recorded.andFold C xs) at hBound
            rw [Recorded.cells_andFold] at hBound
            dsimp [S, t] at *
            omega
          by_cases hEven : (row.val - S - 1) % 2 = 0
          · have hIndex : row.val = S + 1 + 2 * t := by dsimp [t]; omega
            have hRow : row = ⟨S + 1 + 2 * t, by
                  change S + 1 + 2 * t < Recorded.cells C (Recorded.andFold C xs)
                  rw [Recorded.cells_andFold]
                  dsimp [S]
                  omega⟩ := Fin.ext hIndex
            rw [hRow, Recorded.andFold_record_zero C xs t ht]
            have hZero := andFoldTail_zero p count z t fld (by rwa [hc, ← hLength]) hWidth
            simpa only [hpCells, hp.arity_eq] using hZero
          · have hIndex : row.val = S + 2 + 2 * t := by dsimp [t]; omega
            have hRow : row = ⟨S + 2 + 2 * t, by
                  change S + 2 + 2 * t < Recorded.cells C (Recorded.andFold C xs)
                  rw [Recorded.cells_andFold]
                  dsimp [S]
                  omega⟩ := Fin.ext hIndex
            have hBack : k - 1 - t < k := by omega
            have hRef : outputRef (p z) (k - 1 - t) =
                ((Recorded.«prefix» C xs).program.output ⟨xs.length - 1 - t, by omega⟩).val := by
              rw [hpOutput ⟨k - 1 - t, hBack⟩]
              simpa only [hLength] using Recorded.prefix_output_getD C xs (xs.length - 1 - t) (by omega)
            have hSelect := andFoldTail_select p count z t fld (by rwa [hc, ← hLength]) hWidth
            rw [hc, hRef, hpCells, hp.arity_eq] at hSelect
            rw [hRow, Recorded.andFold_record_select C xs t ht]
            exact hSelect
  rw [hExpr] at h
  exact h

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
