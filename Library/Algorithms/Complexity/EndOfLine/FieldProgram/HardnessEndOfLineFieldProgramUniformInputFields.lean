import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformInput
import ArithmeticPrograms.CircuitCompiler.UniformBooleanCircuitTable

/-!
# Exact retained predecessor/successor fields

These literal field equations expose the existing source table to the actual
uniform pointer-call compiler. The two codecs use the same gate tags; their
only difference is the source table's two output vectors and two gate banks.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformInput

open FairDivision.Optimization

variable {N gs gp : ℕ}

@[simp] theorem gateFields_length {n g : ℕ} (gate : BoolGate n g) :
    (gateFields gate).length = 3 := by cases gate <;> rfl

@[simp] theorem gateFields_eq_boolean {n g : ℕ} (gate : BoolGate n g) :
    gateFields gate = UniformBooleanCircuitTable.gateFields gate := by
  cases gate <;> simp [gateFields, UniformBooleanCircuitTable.gateFields, Bool.toNat]

@[simp] theorem values_length (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    (values C source).length = 3 + 3 * N + 3 * gs + 3 * gp := by
  have hSucc : (List.ofFn (fun i => gateFields (C.successor.gate i))).flatten.length = 3 * gs := by
    simpa only [List.flatMap_id, List.length_ofFn] using
      FixedBlockWordSlices.flatMap_length
        (List.ofFn (fun i => gateFields (C.successor.gate i))) id 3
        (by intro row hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
  have hPred : (List.ofFn (fun i => gateFields (C.predecessor.gate i))).flatten.length = 3 * gp := by
    simpa only [List.flatMap_id, List.length_ofFn] using
      FixedBlockWordSlices.flatMap_length
        (List.ofFn (fun i => gateFields (C.predecessor.gate i))) id 3
        (by intro row hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
  simp only [values, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn, hSucc, hPred]
  omega

/-- Every actual source field is read without clipping. -/
theorem slot_encode_exact (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (i : ℕ) (hi : i < (values C source).length) :
    UniformNatTable.slot (encode C source) i = (values C source).getD i 0 := by
  rw [encode, UniformNatTable.slot_encode _ _ _ hi]
  apply min_eq_left
  apply values_bounded C source
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem flatten_three_getD (rows : List (List ℕ))
    (hRows : ∀ row ∈ rows, row.length = 3) (i j : ℕ)
    (hi : i < rows.length) (hj : j < 3) :
    rows.flatten.getD (3 * i + j) 0 = (rows[i]).getD j 0 := by
  simpa [List.flatMap_id] using
    FixedBlockWordSlices.flatMap_field rows id 3 hRows ⟨i, hi⟩ ⟨j, hj⟩

/-- The first retained output vector is the actual successor output map. -/
theorem successor_output_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (j : Fin N) :
    UniformNatTable.slot (encode C source) (3 + N + j.val) = (C.successor.output j).val := by
  rw [slot_encode_exact C source _ (by rw [values_length]; omega)]
  have hPrefix : ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0)).length = 3 + N := by simp <;> omega
  have hValues : values C source =
      ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0)) ++
        (List.ofFn (fun i => (C.successor.output i).val) ++
          List.ofFn (fun i => (C.predecessor.output i).val) ++
          (List.ofFn (fun i => gateFields (C.successor.gate i))).flatten ++
          (List.ofFn (fun i => gateFields (C.predecessor.gate i))).flatten) := by
    simp [values, List.append_assoc]
  rw [hValues, List.getD_append_right _ _ 0 _ (by rw [hPrefix]; omega)]
  rw [hPrefix, Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
  rw [List.getD_append _ _ 0 _ (by simpa using j.isLt)]
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp

/-- The second retained output vector is the actual predecessor output map. -/
theorem predecessor_output_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (j : Fin N) :
    UniformNatTable.slot (encode C source) (3 + 2 * N + j.val) = (C.predecessor.output j).val := by
  rw [slot_encode_exact C source _ (by rw [values_length]; omega)]
  have hPrefix : ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0) ++
      List.ofFn (fun i => (C.successor.output i).val)).length = 3 + 2 * N := by simp <;> omega
  have hValues : values C source =
      ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0) ++
        List.ofFn (fun i => (C.successor.output i).val)) ++
        (List.ofFn (fun i => (C.predecessor.output i).val) ++
          (List.ofFn (fun i => gateFields (C.successor.gate i))).flatten ++
          (List.ofFn (fun i => gateFields (C.predecessor.gate i))).flatten) := by
    simp [values, List.append_assoc]
  rw [hValues, List.getD_append_right _ _ 0 _ (by rw [hPrefix]; omega)]
  rw [hPrefix, Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
  rw [List.getD_append _ _ 0 _ (by simpa using j.isLt)]
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp

/-- Literal gate fields of the first retained circuit. -/
theorem successor_field_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (i : Fin gs) (j : ℕ) (hj : j < 3) :
    UniformNatTable.slot (encode C source) (3 + 3 * N + 3 * i.val + j) =
      (UniformBooleanCircuitTable.gateFields (C.successor.gate i)).getD j 0 := by
  have hGateIndex : 3 * i.val + j < 3 * gs := by omega
  rw [slot_encode_exact C source _ (by rw [values_length]; omega)]
  have hPrefix : ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0) ++
      List.ofFn (fun i => (C.successor.output i).val) ++
      List.ofFn (fun i => (C.predecessor.output i).val)).length = 3 + 3 * N := by simp <;> omega
  have hValues : values C source =
      ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0) ++
        List.ofFn (fun i => (C.successor.output i).val) ++
        List.ofFn (fun i => (C.predecessor.output i).val)) ++
        ((List.ofFn (fun i => gateFields (C.successor.gate i))).flatten ++
          (List.ofFn (fun i => gateFields (C.predecessor.gate i))).flatten) := by
    simp [values, List.append_assoc]
  rw [hValues, List.getD_append_right _ _ 0 _ (by rw [hPrefix]; omega)]
  rw [hPrefix, show 3 + 3 * N + 3 * i.val + j - (3 + 3 * N) = 3 * i.val + j by omega]
  have hLength : (List.ofFn (fun i => gateFields (C.successor.gate i))).flatten.length = 3 * gs := by
    simpa only [List.flatMap_id, List.length_ofFn] using
      FixedBlockWordSlices.flatMap_length
        (List.ofFn (fun i => gateFields (C.successor.gate i))) id 3
        (by intro row hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
  rw [List.getD_append _ _ 0 _ (by rw [hLength]; exact hGateIndex)]
  have hFlat := flatten_three_getD (List.ofFn (fun k => gateFields (C.successor.gate k)))
    (by intro r hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
    i.val j (by simpa using i.isLt) hj
  simpa only [List.getElem_ofFn, gateFields_eq_boolean] using hFlat

/-- Literal gate fields of the second retained circuit. -/
theorem predecessor_field_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (i : Fin gp) (j : ℕ) (hj : j < 3) :
    UniformNatTable.slot (encode C source) (3 + 3 * N + 3 * gs + 3 * i.val + j) =
      (UniformBooleanCircuitTable.gateFields (C.predecessor.gate i)).getD j 0 := by
  rw [slot_encode_exact C source _ (by rw [values_length]; omega)]
  have hGateLength : (List.ofFn (fun k => gateFields (C.successor.gate k))).flatten.length = 3 * gs := by
    simpa only [List.flatMap_id, List.length_ofFn] using
      FixedBlockWordSlices.flatMap_length
        (List.ofFn (fun i => gateFields (C.successor.gate i))) id 3
        (by intro row hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
  have hPrefix : ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0) ++
      List.ofFn (fun i => (C.successor.output i).val) ++
      List.ofFn (fun i => (C.predecessor.output i).val) ++
      (List.ofFn (fun i => gateFields (C.successor.gate i))).flatten).length =
        3 + 3 * N + 3 * gs := by
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_ofFn, hGateLength]
    omega
  have hValues : values C source =
      ([N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0) ++
        List.ofFn (fun i => (C.successor.output i).val) ++
        List.ofFn (fun i => (C.predecessor.output i).val) ++
        (List.ofFn (fun i => gateFields (C.successor.gate i))).flatten) ++
        (List.ofFn (fun i => gateFields (C.predecessor.gate i))).flatten := by
    simp [values, List.append_assoc]
  rw [hValues, List.getD_append_right _ _ 0 _ (by rw [hPrefix]; omega)]
  rw [hPrefix, show 3 + 3 * N + 3 * gs + 3 * i.val + j - (3 + 3 * N + 3 * gs) = 3 * i.val + j by omega]
  have hFlat := flatten_three_getD (List.ofFn (fun k => gateFields (C.predecessor.gate k)))
    (by intro r hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
    i.val j (by simpa using i.isLt) hj
  simpa only [List.getElem_ofFn, gateFields_eq_boolean] using hFlat

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformInput
