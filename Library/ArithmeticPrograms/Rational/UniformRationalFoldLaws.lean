import ArithmeticPrograms.Rational.UniformRationalExpressionBuilders
import ArithmeticPrograms.WordPrograms.UniformNatTableProduction

/-!
# Exact fields of the actual finite-fold emitters

The row equations expose the seed and every reverse-order arithmetic node.
The conjunction version exposes both its false literal and its select node.
No selected branch or inner coordinate expression is omitted from the table.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalExpressionBuilders

open Complexity UniformRationalProgramTable UniformRationalPostorder

/-- Every literal scalar is bounded by its actual raw fields plus its tag. -/
private theorem literalRule_le (q : ℚ) (z : Word) (i : ℕ) :
    literalRule (fun _ => if q.num < 0 then 1 else 0) (fun _ => q.num.natAbs) (fun _ => q.den)
      (pair z (List.replicate i true)) ≤ q.num.natAbs + q.den + 1 := by
  simp only [literalRule, pairFst_pair, pairSnd_pair, List.length_replicate, literalTag]
  split_ifs <;> omega

private theorem literalRule_field (q : ℚ) (z : Word) (A i : ℕ) (hi : i < 11 + A) :
    literalRule (fun _ => if q.num < 0 then 1 else 0) (fun _ => q.num.natAbs) (fun _ => q.den)
      (pair z (List.replicate i true)) = (Record.literal q).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [literalRule, Record.literal, Record.field, Record.scalar, literalTag]
  · simp [literalRule, Record.literal, Record.field, h, hi, literalTag,
      show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]

/-- The actual fold ruler never clips its actual emitted fields. -/
theorem foldValue_le_width («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ)
    (z : Word) (i : ℕ) (hi : i < foldCount «prefix» count z) :
    foldValue «prefix» count opcode q (pair z (List.replicate i true)) ≤ foldWidth «prefix» count opcode q z := by
  simp only [foldValue, pairFst_pair, pairSnd_pair, List.length_replicate]
  by_cases h0 : i = 0
  · simp only [if_pos h0]
    unfold foldWidth
    omega
  simp only [if_neg h0]
  by_cases h1 : i = 1
  · simp only [if_pos h1]
    unfold foldWidth
    omega
  simp only [if_neg h1]
  by_cases h2 : i = 2
  · simp only [if_pos h2]
    unfold foldWidth
    omega
  simp only [if_neg h2]
  by_cases h3 : i = 3
  · simp only [if_pos h3]
    unfold foldWidth
    omega
  simp only [if_neg h3]
  by_cases h4 : i = 4
  · simp only [if_pos h4]
    unfold foldWidth
    omega
  simp only [if_neg h4]
  by_cases hOld : (i - 5) / rowWidth («prefix» z) < cells («prefix» z)
  · rw [if_pos hOld]
    have hField := UniformNatTable.slot_le_width («prefix» z)
      (4 + outputs («prefix» z) + rowWidth («prefix» z) * ((i - 5) / rowWidth («prefix» z)) +
        (i - 5) % rowWidth («prefix» z))
    unfold recordField foldWidth
    omega
  rw [if_neg hOld]
  by_cases hSeed : (i - 5) / rowWidth («prefix» z) = cells («prefix» z)
  · rw [if_pos hSeed]
    exact (literalRule_le q z _).trans
      (show q.num.natAbs + q.den + 1 ≤ foldWidth «prefix» count opcode q z by
        unfold foldWidth
        omega)
  rw [if_neg hSeed]
  have hRow : (i - 5) / rowWidth («prefix» z) < cells («prefix» z) + 1 + count z := by
    apply (Nat.div_lt_iff_lt_mul (by unfold rowWidth; omega)).mpr
    have hRange : i - 5 < rowWidth («prefix» z) * (cells («prefix» z) + 1 + count z) := by
      unfold foldCount at hi
      omega
    simpa only [Nat.mul_comm] using hRange
  have hRef := UniformNatTable.slot_le_width («prefix» z)
    (4 + (count z - 1 - ((i - 5) / rowWidth («prefix» z) - cells («prefix» z) - 1)))
  unfold binaryScalar outputRef foldWidth
  split_ifs <;> omega

private theorem fold_slot («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ)
    (z : Word) (i : ℕ) (hi : i < foldCount «prefix» count z) :
    UniformNatTable.slot
      (UniformNatTable.produce (foldWidth «prefix» count opcode q) (foldCount «prefix» count)
        (foldValue «prefix» count opcode q) z) i =
      foldValue «prefix» count opcode q (pair z (List.replicate i true)) :=
  UniformNatTable.produce_slot _ _ _ z i hi (foldValue_le_width «prefix» count opcode q z i hi)

def foldTail («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (z : Word) : Word :=
  UniformNatTable.produce (foldWidth «prefix» count opcode q) (foldCount «prefix» count)
    (foldValue «prefix» count opcode q) z

@[simp] theorem foldTail_inputs («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (z : Word) :
    inputs (foldTail «prefix» count opcode q z) = inputs («prefix» z) := by
  simpa [inputs, foldTail, foldValue] using fold_slot «prefix» count opcode q z 0 (by unfold foldCount; omega)

@[simp] theorem foldTail_maxArity («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (z : Word) :
    maxArity (foldTail «prefix» count opcode q z) = maxArity («prefix» z) := by
  simpa [maxArity, foldTail, foldValue] using fold_slot «prefix» count opcode q z 1 (by unfold foldCount; omega)

@[simp] theorem foldTail_cells («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (z : Word) :
    cells (foldTail «prefix» count opcode q z) = cells («prefix» z) + 1 + count z := by
  simpa [cells, foldTail, foldValue] using fold_slot «prefix» count opcode q z 2 (by unfold foldCount; omega)

@[simp] theorem foldTail_outputs («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (z : Word) :
    outputs (foldTail «prefix» count opcode q z) = 1 := by
  simpa [outputs, foldTail, foldValue] using fold_slot «prefix» count opcode q z 3 (by unfold foldCount; omega)

@[simp] theorem foldTail_outputRef («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ) (z : Word) :
    outputRef (foldTail «prefix» count opcode q z) 0 = cells («prefix» z) + count z := by
  simpa [outputRef, foldTail, foldValue] using fold_slot «prefix» count opcode q z 4 (by unfold foldCount; omega)

theorem foldTail_recordField_old («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ)
    (z : Word) (row fld : ℕ) (hr : row < cells («prefix» z)) (hf : fld < rowWidth («prefix» z)) :
    recordField (foldTail «prefix» count opcode q z) row fld = recordField («prefix» z) row fld := by
  have h := fold_slot «prefix» count opcode q z (5 + rowWidth («prefix» z) * row + fld)
    (by unfold foldCount; nlinarith)
  have hDiv : (rowWidth («prefix» z) * row + fld) / rowWidth («prefix» z) = row := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hf]
    omega
  have hMod : (rowWidth («prefix» z) * row + fld) % rowWidth («prefix» z) = fld := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
  have hSub : (5 + rowWidth («prefix» z) * row + fld) - 5 =
      rowWidth («prefix» z) * row + fld := by omega
  have hWidth : rowWidth (foldTail «prefix» count opcode q z) = rowWidth («prefix» z) := by
    simp only [rowWidth, foldTail_maxArity]
  simp only [recordField, foldTail_outputs, hWidth,
    show (4 : ℕ) + 1 = 5 by decide]
  simpa (disch := omega) only [foldTail, foldValue, pairFst_pair, pairSnd_pair,
    List.length_replicate, hSub, hDiv, hMod, if_pos, if_neg, ite_true, ite_false, recordField] using h

theorem foldTail_recordField_seed («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ)
    (z : Word) (fld : ℕ) (hf : fld < rowWidth («prefix» z)) :
    recordField (foldTail «prefix» count opcode q z) (cells («prefix» z)) fld =
      (Record.literal q).field (maxArity («prefix» z)) fld := by
  have h := fold_slot «prefix» count opcode q z (5 + rowWidth («prefix» z) * cells («prefix» z) + fld)
    (by unfold foldCount; nlinarith)
  have hDiv : (rowWidth («prefix» z) * cells («prefix» z) + fld) / rowWidth («prefix» z) =
      cells («prefix» z) := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hf]
    omega
  have hMod : (rowWidth («prefix» z) * cells («prefix» z) + fld) % rowWidth («prefix» z) = fld := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
  have hSub : (5 + rowWidth («prefix» z) * cells («prefix» z) + fld) - 5 =
      rowWidth («prefix» z) * cells («prefix» z) + fld := by omega
  have hWidth : rowWidth (foldTail «prefix» count opcode q z) = rowWidth («prefix» z) := by
    simp only [rowWidth, foldTail_maxArity]
  have hLiteral := literalRule_field q z (maxArity («prefix» z)) fld hf
  simp only [recordField, foldTail_outputs, hWidth,
    show (4 : ℕ) + 1 = 5 by decide]
  simpa (disch := omega) only [foldTail, foldValue, pairFst_pair, pairSnd_pair,
    List.length_replicate, hSub, hDiv, hMod, if_pos, if_neg, ite_true, ite_false, hLiteral] using h

theorem foldTail_recordField_step («prefix» : Word → Word) (count : Word → ℕ) (opcode : ℕ) (q : ℚ)
    (z : Word) (t fld : ℕ) (ht : t < count z) (hf : fld < rowWidth («prefix» z)) :
    recordField (foldTail «prefix» count opcode q z) (cells («prefix» z) + 1 + t) fld =
      binaryScalar opcode (outputRef («prefix» z) (count z - 1 - t)) (cells («prefix» z) + t) fld := by
  have h := fold_slot «prefix» count opcode q z
    (5 + rowWidth («prefix» z) * (cells («prefix» z) + 1 + t) + fld)
    (by unfold foldCount; nlinarith)
  have hDiv : (rowWidth («prefix» z) * (cells («prefix» z) + 1 + t) + fld) /
      rowWidth («prefix» z) = cells («prefix» z) + 1 + t := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hf]
    omega
  have hMod : (rowWidth («prefix» z) * (cells («prefix» z) + 1 + t) + fld) %
      rowWidth («prefix» z) = fld := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
  have hSub : (5 + rowWidth («prefix» z) * (cells («prefix» z) + 1 + t) + fld) - 5 =
      rowWidth («prefix» z) * (cells («prefix» z) + 1 + t) + fld := by omega
  have hOffset : cells («prefix» z) + 1 + t - cells («prefix» z) - 1 = t := by omega
  have hWidth : rowWidth (foldTail «prefix» count opcode q z) = rowWidth («prefix» z) := by
    simp only [rowWidth, foldTail_maxArity]
  simp only [recordField, foldTail_outputs, hWidth,
    show (4 : ℕ) + 1 = 5 by decide]
  simpa (disch := omega) only [foldTail, foldValue, pairFst_pair, pairSnd_pair,
    List.length_replicate, hSub, hDiv, hMod, if_pos, if_neg, ite_true, ite_false, hOffset] using h

/-- Every actual conjunction-fold field also fits the supplied literal ruler. -/
theorem andFoldValue_le_width («prefix» : Word → Word) (count : Word → ℕ) (z : Word) (i : ℕ)
    (hi : i < andFoldCount «prefix» count z) :
    andFoldValue «prefix» count (pair z (List.replicate i true)) ≤ andFoldWidth «prefix» count z := by
  simp only [andFoldValue, pairFst_pair, pairSnd_pair, List.length_replicate]
  split_ifs with h0 h1 h2 h3 h4 hOld hSeed hEven
  · unfold andFoldWidth; omega
  · unfold andFoldWidth; omega
  · unfold andFoldWidth; omega
  · unfold andFoldWidth; omega
  · unfold andFoldWidth; omega
  · have hField := UniformNatTable.slot_le_width («prefix» z)
      (4 + outputs («prefix» z) + rowWidth («prefix» z) * ((i - 5) / rowWidth («prefix» z)) +
        (i - 5) % rowWidth («prefix» z))
    unfold recordField andFoldWidth
    omega
  · have h := literalRule_le 1 z ((i - 5) % rowWidth («prefix» z))
    norm_num [literalRule] at h ⊢
    unfold andFoldWidth
    omega
  · have h := literalRule_le 0 z ((i - 5) % rowWidth («prefix» z))
    norm_num [literalRule] at h ⊢
    unfold andFoldWidth
    omega
  · have hRow : (i - 5) / rowWidth («prefix» z) < cells («prefix» z) + 1 + 2 * count z := by
      apply (Nat.div_lt_iff_lt_mul (by unfold rowWidth; omega)).mpr
      have hRange : i - 5 < rowWidth («prefix» z) *
          (cells («prefix» z) + 1 + 2 * count z) := by
        unfold andFoldCount at hi
        omega
      simpa only [Nat.mul_comm] using hRange
    have hRef := UniformNatTable.slot_le_width («prefix» z)
      (4 + (count z - 1 - (((i - 5) / rowWidth («prefix» z) - cells («prefix» z) - 1) / 2)))
    unfold selectScalar outputRef andFoldWidth selectTag
    split_ifs <;> omega

end FairDivision.Optimization.UniformRationalExpressionBuilders
