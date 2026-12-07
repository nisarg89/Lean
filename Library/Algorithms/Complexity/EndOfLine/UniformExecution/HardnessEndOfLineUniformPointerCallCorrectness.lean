import Algorithms.Complexity.EndOfLine.UniformExecution.HardnessEndOfLineUniformPointerCall
import ArithmeticPrograms.WordPrograms.UniformBooleanCallCorrectness
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformInputFields
import ArithmeticPrograms.Rational.UniformRationalProgramObservation
import ArithmeticPrograms.CircuitCompiler.RationalAIGInstruction

/-!
# Native agreement for the actual retained pointer-call stage

A genuine pointer row reconstructs the named output restriction of the
retained predecessor/successor circuit and gathers exactly the shared
fraction registers at its argument addresses. The complete actual Boolean
compiler then gives the same graph and raw fanin as `callStage`. Every other
row keeps the original graph and returns the already existing false fanin.

The room and table bounds here are local construction bounds; the final
Program resource theorem supplies them uniformly. They express no semantic
property of the field and contain no implementation oracle.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformPointerCall

open FairDivision.Optimization Complexity Std.Sat
open AIGRawBuilder AIGExpression RationalAIGMacros RationalCircuitProgram
open UniformRationalProgramTable UniformNatTable UniformCompilerTemplate

variable {N gs gp K U W inputs cells outputs : ℕ}

/-- The actual retained circuit, restricted to one named output. -/
def pointerCircuit (C : EOLCircuitPair N gs gp) (pred : Bool) (j : Fin N) :
    BoolCircuit N 1 (if pred then gp else gs) :=
  match pred with
  | false => outputCircuit C.successor j
  | true => outputCircuit C.predecessor j

def pointerRecord (C : EOLCircuitPair N gs gp) (pred : Bool) (j : Fin N) (args : Fin N → Fin cells) : Record :=
  .pointerCall (if pred then 1 else 0) j.val (if pred then gp else gs)
    (List.ofFn (fun i => (args i).val))

def pointerOp (C : EOLCircuitPair N gs gp) (pred : Bool) (j : Fin N)
    (args : Fin N → Fin cells) : Op inputs cells :=
  match pred with
  | false => .circuit N gs (outputCircuit C.successor j) C.successorScoped args
  | true => .circuit N gp (outputCircuit C.predecessor j) C.predecessorScoped args

/-- A Program's own observation theorem supplies these literal readings.
No canonical table width is imposed on the immutable Program word. -/
structure Agrees (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (record : Record) (z : Word) (aig : AIG (Fin K))
    (cell : Fin cells → FractionRegister U) : Prop where
  source_eq : source z = UniformInput.encode C sourceBits
  graph_eq : UniformRationalInstructionFrame.graph (frame z) = UniformAIG.encode W aig
  bank_eq : UniformRationalInstructionFrame.cellBank (frame z) =
    UniformFractionRegisters.encode W (List.ofFn cell)
  scalar_eq : ∀ i, i < 11 + N → scalar z i = record.field N i

private theorem bitWidth_encode (rs : List (FractionRegister U))
    (hFits : UniformFractionRegisters.Fits W rs) :
    UniformFractionRegisters.bitWidth (UniformFractionRegisters.encode W rs) = U := by
  have hU : U ≤ W := hFits _ (by simp [UniformFractionRegisters.fields])
  simp [UniformFractionRegisters.bitWidth, UniformFractionRegisters.encode,
    UniformFractionRegisters.fields, UniformNatTable.slot_encode, min_eq_left hU]

private theorem pointer_scalar {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell) :
    scalar z 0 = pointerTag ∧
      scalar z 9 = (if pred then 1 else 0) ∧ scalar z 10 = j.val ∧
      (∀ a : Fin N, scalar z (11 + a.val) = (args a).val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pointerRecord, Record.pointerCall, Record.field, Record.scalar] using
      h.scalar_eq 0 (by omega)
  · simpa [pointerRecord, Record.pointerCall, Record.field, Record.scalar] using
      h.scalar_eq 9 (by omega)
  · simpa [pointerRecord, Record.pointerCall, Record.field, Record.scalar] using
      h.scalar_eq 10 (by omega)
  · intro a
    simpa [pointerRecord, Record.pointerCall, Record.field, a.isLt,
      List.getD_eq_getElem, List.getElem_ofFn] using h.scalar_eq (11 + a.val) (by omega)

private theorem flatten_three_getD (rows : List (List ℕ))
    (hRows : ∀ row ∈ rows, row.length = 3) (i j : ℕ)
    (hi : i < rows.length) (hj : j < 3) :
    rows.flatten.getD (3 * i + j) 0 = (rows[i]).getD j 0 := by
  simpa [List.flatMap_id] using
    FixedBlockWordSlices.flatMap_field rows id 3 hRows ⟨i, hi⟩ ⟨j, hj⟩

private theorem boolean_values_gate {n g : ℕ} (C : BoolCircuit n 1 g)
    (i : Fin g) (j : ℕ) (hj : j < 3) :
    (UniformBooleanCircuitTable.values C).getD (4 + 3 * i.val + j) 0 =
      (UniformBooleanCircuitTable.gateFields (C.gate i)).getD j 0 := by
  have hFlat := flatten_three_getD
    (List.ofFn (fun k => UniformBooleanCircuitTable.gateFields (C.gate k)))
    (by intro r hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
        exact UniformBooleanCircuitTable.gateFields_length _)
    i.val j (by simpa using i.isLt) hj
  have hPrefix : ([n, g, 1] ++ List.ofFn (fun k => (C.output k).val)).length = 4 := by simp
  rw [UniformBooleanCircuitTable.values,
    List.getD_append_right _ _ 0 _ (by rw [hPrefix]; omega), hPrefix,
    show 4 + 3 * i.val + j - 4 = 3 * i.val + j by omega]
  simpa only [List.getElem_ofFn] using hFlat

/-- Every source-field request names the exact gate/output field of the
actual selected one-output circuit. -/
theorem circuitField_code {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell)
    (i : ℕ) (hi : i < 4 + 3 * (if pred then gp else gs)) :
    circuitField (pair z (List.replicate i true)) =
      (UniformBooleanCircuitTable.values (pointerCircuit C pred j)).getD i 0 := by
  rcases pointer_scalar h with ⟨hTag, hPred, hOutput, hArgs⟩
  have hBits : bits z = N := by simp [bits, h.source_eq]
  have hGates : gates z = if pred then gp else gs := by
    cases pred <;> simp [gates, predecessor, hPred, h.source_eq]
  by_cases h0 : i = 0
  · subst i
    cases pred <;> simp [circuitField, hBits, pointerCircuit, UniformBooleanCircuitTable.values]
  by_cases h1 : i = 1
  · subst i
    cases pred <;> simp [circuitField, hBits, hGates, pointerCircuit, UniformBooleanCircuitTable.values]
  by_cases h2 : i = 2
  · subst i
    cases pred <;> simp [circuitField, hBits, hGates, pointerCircuit, UniformBooleanCircuitTable.values]
  by_cases h3 : i = 3
  · subst i
    cases pred
    · simpa [circuitField, hBits, outputPosition, predecessor, hPred, hOutput,
        h.source_eq, pointerCircuit, UniformBooleanCircuitTable.values, outputCircuit] using
        UniformInput.successor_output_encode C sourceBits j
    · have hPosition : 3 + N + N + j.val = 3 + 2 * N + j.val := by omega
      simpa [circuitField, hBits, outputPosition, predecessor, hPred, hOutput,
        h.source_eq, hPosition, pointerCircuit, UniformBooleanCircuitTable.values, outputCircuit] using
        UniformInput.predecessor_output_encode C sourceBits j
  have hFour : 4 ≤ i := by omega
  let row := (i - 4) / 3
  let column := (i - 4) % 3
  have hColumn : column < 3 := Nat.mod_lt _ (by decide)
  have hRow : row < if pred then gp else gs := by
    dsimp [row]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
    omega
  have hIndex : i = 4 + 3 * row + column := by
    dsimp [row, column]
    have hDivision := Nat.mod_add_div (i - 4) 3
    omega
  have hRead : circuitField (pair z (List.replicate i true)) =
      slot (source z) (gatePosition z row column) := by
    simp only [circuitField, pairFst_pair, pairSnd_pair, List.length_replicate,
      h0, h1, h2, h3, ite_false, row, column]
  rw [hRead, hIndex, boolean_values_gate (pointerCircuit C pred j) ⟨row, hRow⟩ column hColumn]
  cases pred
  · simpa [hBits, gatePosition, predecessor, hPred, h.source_eq, pointerCircuit, outputCircuit] using
      UniformInput.successor_field_encode C sourceBits ⟨row, hRow⟩ column hColumn
  · simpa [hBits, gatePosition, predecessor, hPred, h.source_eq, pointerCircuit, outputCircuit,
      Nat.add_assoc] using
      UniformInput.predecessor_field_encode C sourceBits ⟨row, hRow⟩ column hColumn

/-- The emitted pointer circuit is a literal encoding of the actual
retained circuit with the named output; no semantic circuit choice occurs. -/
theorem circuitTable_code {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell) :
    circuitTable z = UniformBooleanCircuitTable.encode W (pointerCircuit C pred j) := by
  have hPred := (pointer_scalar h).2.1
  have hGates : gates z = if pred then gp else gs := by
    cases pred <;> simp [gates, predecessor, hPred, h.source_eq]
  have hWidth : width (UniformRationalInstructionFrame.graph (frame z)) = W := by
    simp [h.graph_eq, UniformAIG.encode]
  unfold circuitTable UniformBooleanCircuitTable.encode
  rw [← hWidth]
  apply UniformNatTable.produce_eq_encode
  · simp [UniformBooleanCircuitTable.values_length, hGates]
  · intro i hi
    exact circuitField_code h i (by simpa [hGates] using hi)

/-- An actual argument field is copied from the original shared cell bank. -/
theorem argumentField_code {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell)
    (hBank : UniformFractionRegisters.Fits W (List.ofFn cell))
    (i : ℕ) (hi : i < 2 + (1 + 2 * U) * N) :
    argumentField (pair z (List.replicate i true)) =
      (UniformFractionRegisters.fields (List.ofFn (fun a => cell (args a)))).getD i 0 := by
  have hU : UniformFractionRegisters.bitWidth
      (UniformRationalInstructionFrame.cellBank (frame z)) = U := by
    rw [h.bank_eq]
    exact bitWidth_encode _ hBank
  rcases pointer_scalar h with ⟨hTag, hPred, hOutput, hArgs⟩
  by_cases h0 : i = 0
  · subst i
    simp [argumentField, hU, UniformFractionRegisters.fields]
  by_cases h1 : i = 1
  · subst i
    simp [argumentField, hU, bits, h.source_eq, UniformFractionRegisters.fields]
  have hTwo : 2 ≤ i := by omega
  let row := (i - 2) / (1 + 2 * U)
  let column := (i - 2) % (1 + 2 * U)
  have hStride : 0 < 1 + 2 * U := by omega
  have hColumn : column < 1 + 2 * U := Nat.mod_lt _ hStride
  have hRow : row < N := by
    dsimp [row]
    apply (Nat.div_lt_iff_lt_mul hStride).mpr
    rw [Nat.mul_comm N]
    omega
  have hIndex : i - 2 = (1 + 2 * U) * row + column := by
    dsimp [row, column]
    have hDivision := Nat.mod_add_div (i - 2) (1 + 2 * U)
    omega
  have hReference := hArgs ⟨row, hRow⟩
  have hRead := UniformFractionRegisters.field_encode W (List.ofFn cell) hBank
    (args ⟨row, hRow⟩).val column (by simp) hColumn
  have hFlat := UniformFractionRegisters.flatMap_row_getD
    (List.ofFn (fun a => cell (args a))) row column (by simp [hRow]) hColumn
  simp only [argumentField, pairFst_pair, pairSnd_pair, List.length_replicate, h0, h1, hU,
    ite_false]
  change UniformFractionRegisters.field (UniformRationalInstructionFrame.cellBank (frame z))
      (scalar z (11 + row)) column = _
  rw [hReference, h.bank_eq, hRead, UniformFractionRegisters.fields,
    List.getD_append_right _ _ 0 _ (by simpa using hTwo)]
  simp only [List.length_cons, List.length_nil]
  rw [hIndex]
  simpa only [List.getElem_ofFn] using hFlat.symm

/-- Gathering changes only the table's row order, retaining actual raw
sign/numerator/denominator references exactly. -/
theorem argumentBank_code {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell)
    (hBank : UniformFractionRegisters.Fits W (List.ofFn cell)) :
    argumentBank z = UniformFractionRegisters.encode W (List.ofFn (fun a => cell (args a))) := by
  have hU : UniformFractionRegisters.bitWidth
      (UniformRationalInstructionFrame.cellBank (frame z)) = U := by
    rw [h.bank_eq]
    exact bitWidth_encode _ hBank
  have hWidth : width (UniformRationalInstructionFrame.graph (frame z)) = W := by
    simp [h.graph_eq, UniformAIG.encode]
  unfold argumentBank UniformFractionRegisters.encode
  rw [← hWidth]
  apply UniformNatTable.produce_eq_encode
  · simp [hU, bits, h.source_eq, UniformFractionRegisters.fields_length]
  · intro i hi
    exact argumentField_code h hBank i (by simpa [hU, bits, h.source_eq] using hi)

/-- The selected subbank inherits all raw-address bounds from the existing
cell bank. Its new row-count header is bounded by N. -/
theorem argumentBank_fits (cell : Fin cells → FractionRegister U) (args : Fin N → Fin cells)
    (hN : N ≤ W) (hBank : UniformFractionRegisters.Fits W (List.ofFn cell)) :
    UniformFractionRegisters.Fits W (List.ofFn (fun a => cell (args a))) := by
  intro value hValue
  simp only [UniformFractionRegisters.fields, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.length_ofFn] at hValue
  rcases hValue with hHeader | hRows
  · rcases hHeader with rfl | rfl
    · exact hBank _ (by simp [UniformFractionRegisters.fields])
    · exact hN
  · obtain ⟨r, hr, hField⟩ := hRows
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    apply hBank
    simp only [UniformFractionRegisters.fields, List.mem_append,
      List.mem_flatMap, List.mem_ofFn]
    exact Or.inr ⟨cell (args a), ⟨args a, rfl⟩, hField⟩

/-- Exact Boolean-call request, before any bit-blaster gate is run. -/
theorem request_code {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell)
    (hBank : UniformFractionRegisters.Fits W (List.ofFn cell)) :
    request z = UniformBooleanCall.requestCode W (pointerCircuit C pred j)
      (fun a => cell (args a)) aig := by
  rw [request, h.graph_eq, circuitTable_code h, argumentBank_code h hBank]
  rfl

set_option maxHeartbeats 1000000 in
/-- Actual complete retained-pointer compilation equals the native Boolean
call, including its real graph and complemented raw output fanin. -/
theorem compile_pointer (backend : WordBackend) (hBackend : backend.Correct)
    {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell)
    (hCircuit : UniformBooleanCircuitTable.Fits W (pointerCircuit C pred j))
    (hBank : UniformFractionRegisters.Fits W (List.ofFn cell))
    (hValid : ∀ a, ValidFraction aig (cell a))
    (hRoom : K + U + 2 * (aig.decls.size +
      5 * primitiveBudget U * ((if pred then gp else gs) + 1) + 10) ≤ W) :
    compile backend z =
      let r := RationalAIGBooleanCall.compile (pointerCircuit C pred j) (fun a => cell (args a)) aig
      pair (UniformAIG.encode W r.2) (List.replicate (r.1 0).val true) := by
  have hTag := (pointer_scalar h).1
  have hN : N ≤ W := hCircuit _ (by simp [UniformBooleanCircuitTable.values])
  have hArguments := argumentBank_fits cell args hN hBank
  let r := RationalAIGBooleanCall.compile (pointerCircuit C pred j) (fun a => cell (args a)) aig
  have hCompile : UniformBooleanCall.compile backend (request z) =
      pair (UniformVectorTable.encode W (UniformVectorTable.addresses r.1)) (UniformAIG.encode W r.2) := by
    rw [request_code h hBank]
    exact UniformBooleanCall.compile_correct (W := W) backend hBackend
      (pointerCircuit C pred j) (fun a => cell (args a)) aig hCircuit hArguments
      (fun a => hValid (args a)) hRoom
  have hSize := RationalAIGBooleanCall.prefix_size (pointerCircuit C pred j)
    (fun a => cell (args a)) (if pred then gp else gs) aig
  have hWire := UniformBooleanCall.native_prefix_valid (pointerCircuit C pred j)
    (fun a => cell (args a)) aig (fun a => hValid (args a)) (if pred then gp else gs)
  have hOutput : validWire r.2 (r.1 0) := by
    exact hWire ((pointerCircuit C pred j).output 0)
  have hBound : (r.1 0).val ≤ W := by
    have hRaw : (r.1 0).val < 2 * r.2.decls.size :=
      UniformAIG.fanin_lt_twice_size r.2 _ hOutput
    change r.2.decls.size ≤ _ at hSize
    nlinarith
  have hFit : ∀ v ∈ UniformVectorTable.addresses r.1, v ≤ W := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    rw [Fin.eq_zero i]
    exact hBound
  have hOne : 1 ≤ W := by have := aig.hzero; omega
  have hWord : UniformVectorTable.get (UniformVectorTable.encode W (UniformVectorTable.addresses r.1)) 0 =
      (r.1 0).val := vectorCode_get r.1 hOne hFit 0
  let format (reply : Word) := pair (UniformAIG.resultGraph reply)
    (List.replicate (UniformVectorTable.get (pairFst reply) 0) true)
  change compile backend z = pair (UniformAIG.encode W r.2) (List.replicate (r.1 0).val true)
  calc
    _ = format (UniformBooleanCall.compile backend (request z)) := by
      rw [compile, ite_eq_left hTag]
    _ = format (pair (UniformVectorTable.encode W (UniformVectorTable.addresses r.1))
        (UniformAIG.encode W r.2)) := congrArg format hCompile
    _ = _ := by simp only [format, UniformAIG.resultGraph, pairSnd_pair, pairFst_pair, hWord]

/-- The native `callStage` is the same named restricted Boolean call. -/
theorem callStage_pointer (C : EOLCircuitPair N gs gp) (pred : Bool) (j : Fin N)
    (args : Fin N → Fin cells) (cell : Fin cells → FractionRegister U) (aig : AIG (Fin K)) :
    RationalAIGInstruction.callStage (pointerOp (inputs := inputs) C pred j args) cell aig =
      let r := RationalAIGBooleanCall.compile (pointerCircuit C pred j) (fun a => cell (args a)) aig
      (r.1 0, r.2) := by
  cases pred <;> rfl

/-- Native agreement in the exact value/graph order consumed by the
uniform rational Program loop. -/
theorem compile_pointer_callStage (backend : WordBackend) (hBackend : backend.Correct)
    {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool}
    {pred : Bool} {j : Fin N} {args : Fin N → Fin cells} {z : Word}
    {aig : AIG (Fin K)} {cell : Fin cells → FractionRegister U}
    (h : Agrees (W := W) C sourceBits (pointerRecord C pred j args) z aig cell)
    (hCircuit : UniformBooleanCircuitTable.Fits W (pointerCircuit C pred j))
    (hBank : UniformFractionRegisters.Fits W (List.ofFn cell))
    (hValid : ∀ a, ValidFraction aig (cell a))
    (hRoom : K + U + 2 * (aig.decls.size +
      5 * primitiveBudget U * ((if pred then gp else gs) + 1) + 10) ≤ W) :
    compile backend z =
      let r := RationalAIGInstruction.callStage (pointerOp (inputs := inputs) C pred j args) cell aig
      pair (UniformAIG.encode W r.2) (List.replicate r.1.val true) := by
  rw [callStage_pointer]
  exact compile_pointer backend hBackend h hCircuit hBank hValid hRoom

/-- No graph operation or truth-test is performed on a nonpointer row. -/
theorem compile_nonpointer (backend : WordBackend) {z : Word} {aig : AIG (Fin K)}
    (hGraph : UniformRationalInstructionFrame.graph (frame z) = UniformAIG.encode W aig)
    (hTag : scalar z 0 ≠ pointerTag) :
    compile backend z = pair (UniformAIG.encode W aig) [] := by
  simp [compile, hTag, hGraph]



/-- Only an actual circuit instruction needs a circuit-table fit proof. -/
def CallFits (W : ℕ) : Op inputs cells → Prop
  | .circuit _ _ C _ _ => UniformBooleanCircuitTable.Fits W C
  | _ => True

/-- The exact local native graph room required for the actual Boolean gate
pass; nonpointer rows do not invoke that pass. -/
def CallRoom (K U W size : ℕ) : Op inputs cells → Prop
  | .circuit _ gates _ _ _ =>
      K + U + 2 * (size + 5 * primitiveBudget U * (gates + 1) + 10) ≤ W
  | _ => True

private theorem nonpointer_native {C : EOLCircuitPair N gs gp} {record : Record}
    {op : Op inputs cells} (hMatch : InstructionMatches C record op)
    (hTag : record.opcode ≠ pointerTag) (cell : Fin cells → FractionRegister U)
    (aig : AIG (Fin K)) :
    RationalAIGInstruction.callStage op cell aig = (RationalAIGBooleanCall.falseWire, aig) := by
  cases hMatch <;>
    simp_all [Record.literal, Record.coordinate, Record.unary, Record.binary,
      Record.select, Record.pointerCall, RationalAIGInstruction.callStage] <;> rfl

/-- Generic exact pointer-stage/native agreement for the current observed
row. It consumes literal source/graph/bank/scalar observations, so callers
need not manufacture a particular nested frame constructor. -/
theorem callStage_code (backend : WordBackend) (hBackend : backend.Correct)
    {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool} {record : Record}
    {op : Op inputs cells} {z : Word} {aig : AIG (Fin K)}
    {cell : Fin cells → FractionRegister U}
    (hMatch : InstructionMatches C record op)
    (h : Agrees (W := W) C sourceBits record z aig cell)
    (hCircuit : CallFits W op)
    (hBank : UniformFractionRegisters.Fits W (List.ofFn cell))
    (hValid : ∀ a, ValidFraction aig (cell a))
    (hRoom : CallRoom K U W aig.decls.size op) :
    compile backend z =
      let r := RationalAIGInstruction.callStage op cell aig
      pair (UniformAIG.encode W r.2) (List.replicate r.1.val true) := by
  by_cases hPointer : record.opcode = pointerTag
  · cases hMatch with
    | successor j args =>
        simpa [pointerOp, pointerCircuit, pointerRecord, CallFits, CallRoom] using
          compile_pointer_callStage (inputs := inputs) backend hBackend
            (pred := false) (j := j) (args := args) h hCircuit hBank hValid hRoom
    | predecessor j args =>
        simpa [pointerOp, pointerCircuit, pointerRecord, CallFits, CallRoom] using
          compile_pointer_callStage (inputs := inputs) backend hBackend
            (pred := true) (j := j) (args := args) h hCircuit hBank hValid hRoom
    | literal q => norm_num [Record.literal, literalTag, pointerTag] at hPointer
    | coordinate j => norm_num [Record.coordinate, coordinateTag, pointerTag] at hPointer
    | add i j => norm_num [Record.binary, addTag, pointerTag] at hPointer
    | sub i j => norm_num [Record.binary, subTag, pointerTag] at hPointer
    | mul i j => norm_num [Record.binary, mulTag, pointerTag] at hPointer
    | div i j => norm_num [Record.binary, divTag, pointerTag] at hPointer
    | negate i => norm_num [Record.unary, negateTag, pointerTag] at hPointer
    | maximum i j => norm_num [Record.binary, maximumTag, pointerTag] at hPointer
    | minimum i j => norm_num [Record.binary, minimumTag, pointerTag] at hPointer
    | leq i j => norm_num [Record.binary, leqTag, pointerTag] at hPointer
    | less i j => norm_num [Record.binary, lessTag, pointerTag] at hPointer
    | equal i j => norm_num [Record.binary, equalTag, pointerTag] at hPointer
    | select c i j => norm_num [Record.select, selectTag, pointerTag] at hPointer
  · have hRead : scalar z 0 = record.opcode := by
      simpa [Record.field, Record.scalar] using h.scalar_eq 0 (by omega)
    have hTag : scalar z 0 ≠ pointerTag := by simpa [hRead] using hPointer
    rw [nonpointer_native hMatch hPointer cell aig]
    simpa [RationalAIGBooleanCall.falseWire] using compile_nonpointer backend h.graph_eq hTag

/-- Convert exact Program observations to the current-row frame invariant.
The input register bank is irrelevant to a pointer call: only the original
source component, current graph, actual shared cells and current row are read. -/
def Agrees.of_describes (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (p : Fragment inputs outputs) (programWord z : Word)
    (description : Describes C p programWord) (i : Fin p.cells)
    (aig : AIG (Fin K)) (cell : Fin p.cells → FractionRegister U)
    (hSource : source z = UniformInput.encode C sourceBits)
    (hGraph : UniformRationalInstructionFrame.graph (frame z) = UniformAIG.encode W aig)
    (hBank : UniformRationalInstructionFrame.cellBank (frame z) =
      UniformFractionRegisters.encode W (List.ofFn cell))
    (hProgram : UniformRationalInstructionFrame.program (frame z) = programWord)
    (hRow : UniformRationalInstructionFrame.row (frame z) = i.val) :
    Agrees (W := W) C sourceBits (description.recording.code i) z aig cell where
  source_eq := hSource
  graph_eq := hGraph
  bank_eq := hBank
  scalar_eq k hk := by
    change recordField (UniformRationalInstructionFrame.program (frame z))
      (UniformRationalInstructionFrame.row (frame z)) k = _
    rw [hProgram, hRow]
    exact description.code_eq i k hk

/-- Direct release API for the native Program induction. The only local
bounds are actual table fits, existing cell-reference validity and the
Boolean gate-pass room needed by that literal instruction. -/
theorem callStage_code_of_describes (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (p : Fragment inputs outputs) (programWord z : Word)
    (description : Describes C p programWord) (i : Fin p.cells)
    (aig : AIG (Fin K)) (cell : Fin p.cells → FractionRegister U)
    (hSource : source z = UniformInput.encode C sourceBits)
    (hGraph : UniformRationalInstructionFrame.graph (frame z) = UniformAIG.encode W aig)
    (hBank : UniformRationalInstructionFrame.cellBank (frame z) =
      UniformFractionRegisters.encode W (List.ofFn cell))
    (hProgram : UniformRationalInstructionFrame.program (frame z) = programWord)
    (hRow : UniformRationalInstructionFrame.row (frame z) = i.val)
    (hCircuit : CallFits W (p.program.code i))
    (hBankFits : UniformFractionRegisters.Fits W (List.ofFn cell))
    (hValid : ∀ a, ValidFraction aig (cell a))
    (hRoom : CallRoom K U W aig.decls.size (p.program.code i)) :
    compile backend z =
      let r := RationalAIGInstruction.callStage (p.program.code i) cell aig
      pair (UniformAIG.encode W r.2) (List.replicate r.1.val true) := by
  exact callStage_code backend hBackend (description.recording.matches i)
    (Agrees.of_describes C sourceBits p programWord z description i aig cell
      hSource hGraph hBank hProgram hRow) hCircuit hBankFits hValid hRoom

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformPointerCall
