import ArithmeticPrograms.CircuitCompiler.UniformCompilerCodeLemmas
import ArithmeticPrograms.CircuitCompiler.UniformAIGConditionalCorrectness

/-! Exact finite-code agreement for each template operator, instantiated
with the concrete scalar implementation and the concrete word backend's
proved constructor contracts. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.Optimization.UniformCompilerTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression UniformAIG UniformNatTable

variable {K U W : ℕ}

theorem write_read_ref (aig : AIG (Fin K)) (r : Wire) (hr : validWire aig r) :
    writeRef (readRef aig r) = r := by
  have hVal : (writeRef (readRef aig r)).val = r.val := by
    simp only [readRef, dif_pos hr, writeRef, fanin_mk_value]
    exact (fanin_value r).symm
  exact congrArg AIG.Fanin.ofRaw hVal

theorem runCode_booleanBinary
    (f : (aig : AIG (Fin K)) → AIG.BinaryInput aig → AIG.Entrypoint (Fin K))
    (aig : AIG (Fin K)) (a b : Wire) :
    runCode (U := U) .bit W (booleanBinary f a b aig) =
      entryCode W (f aig ⟨readRef aig a, readRef aig b⟩) := by
  simp [runCode, registerCode, booleanBinary, entryCode, writeRef, fanin_mk_value]

theorem binaryCall_code (backend : WordBackend) (hBackend : backend.Correct)
    {a b c : «Sort»} (op : Binary a b c)
    (old leftAig rightAig : AIG (Fin K)) (data : Word)
    (left : Register U a) (right : Register U b)
    (hU : wordWidth data = U) (hRoom : PrimitiveRoom W rightAig U)
    (hl : ValidRegister a rightAig left) (hr : ValidRegister b rightAig right) :
    binaryCall backend op (pair (UniformAIG.encode W old) data)
      (runCode a W (left, leftAig)) (runCode b W (right, rightAig)) =
        runCode c W (op.compile left right rightAig) := by
  have hW : U ≤ W := by unfold PrimitiveRoom at hRoom; omega
  have hK : K ≤ W := by unfold PrimitiveRoom at hRoom; omega
  have hSize : 2 * (rightAig.decls.size + 1) ≤ W := by unfold PrimitiveRoom at hRoom; omega
  cases op
  · simp only [binaryCall, Binary.compile, conj, booleanBinary, runCode, registerCode,
      resultWire, resultGraph, pairFst_pair, pairSnd_pair, List.length_replicate]
    have h := callAnd_correct (W := W) rightAig ⟨readRef rightAig left, readRef rightAig right⟩ hK hSize
    rw [write_read_ref rightAig left hl, write_read_ref rightAig right hr] at h
    simpa only [entryCode, writeRef, fanin_mk_value] using h
  · simp only [binaryCall, Binary.compile, disj, booleanBinary, runCode, registerCode,
      resultWire, resultGraph, pairFst_pair, pairSnd_pair, List.length_replicate]
    have h := callOr_correct (W := W) rightAig ⟨readRef rightAig left, readRef rightAig right⟩
      (by unfold PrimitiveRoom at hRoom; omega)
    rw [write_read_ref rightAig left hl, write_read_ref rightAig right hr] at h
    simpa only [entryCode, writeRef, fanin_mk_value] using h
  · simp only [binaryCall, Binary.compile, AIGRawBuilder.xor, booleanBinary, runCode, registerCode,
      resultWire, resultGraph, pairFst_pair, pairSnd_pair, List.length_replicate]
    have h := mkXor_correct (W := W) rightAig ⟨readRef rightAig left, readRef rightAig right⟩
      (by unfold PrimitiveRoom at hRoom; omega)
    rw [write_read_ref rightAig left hl, write_read_ref rightAig right hr] at h
    simpa only [binaryArguments, binaryRequest, UniformAIG.encode, UniformNatTable.width_encode,
      entryCode, writeRef, fanin_mk_value] using h
  · simp only [binaryCall, Binary.compile, AIGRawBuilder.beq, booleanBinary, runCode, registerCode,
      resultWire, resultGraph, pairFst_pair, pairSnd_pair, List.length_replicate]
    have h := mkBEq_correct (W := W) rightAig ⟨readRef rightAig left, readRef rightAig right⟩
      (by unfold PrimitiveRoom at hRoom; omega)
    rw [write_read_ref rightAig left hl, write_read_ref rightAig right hr] at h
    simpa only [binaryArguments, binaryRequest, UniformAIG.encode, UniformNatTable.width_encode,
      entryCode, writeRef, fanin_mk_value] using h
  · rw [binaryCall, wordArguments_code old leftAig rightAig data left right 0 hU hW
      (register_values_fit rightAig left hRoom hl) (register_values_fit rightAig right hRoom hr)]
    exact hBackend.add W rightAig left right hRoom hl hr
  · rw [binaryCall, wordArguments_code old leftAig rightAig data left right 0 hU hW
      (register_values_fit rightAig left hRoom hl) (register_values_fit rightAig right hRoom hr)]
    exact hBackend.sub W rightAig left right hRoom hl hr
  · rw [binaryCall, wordArguments_code old leftAig rightAig data left right 0 hU hW
      (register_values_fit rightAig left hRoom hl) (register_values_fit rightAig right hRoom hr)]
    exact hBackend.mul W rightAig left right hRoom hl hr
  · rw [binaryCall, wordArguments_code old leftAig rightAig data left right 0 hU hW
      (register_values_fit rightAig left hRoom hl) (register_values_fit rightAig right hRoom hr)]
    exact hBackend.equal W rightAig left right hRoom hl hr
  · rw [binaryCall, wordArguments_code old leftAig rightAig data left right 0 hU hW
      (register_values_fit rightAig left hRoom hl) (register_values_fit rightAig right hRoom hr)]
    exact hBackend.less W rightAig left right hRoom hl hr

theorem selectCall_code (backend : WordBackend) (hBackend : backend.Correct) (s : «Sort»)
    (old cAig leftAig rightAig : AIG (Fin K)) (data : Word)
    (condition : Wire) (left right : Register U s)
    (hU : wordWidth data = U) (hRoom : PrimitiveRoom W rightAig U)
    (hc : validWire rightAig condition)
    (hl : ValidRegister s rightAig left) (hr : ValidRegister s rightAig right) :
    selectCall backend s (pair (UniformAIG.encode W old) data)
      (runCode (U := U) .bit W (condition, cAig)) (runCode s W (left, leftAig))
      (runCode s W (right, rightAig)) =
        runCode s W (AIGExpression.select (w := U) condition left right rightAig) := by
  cases s
  · have hWidth : width (UniformAIG.encode W rightAig) = W := by simp [UniformAIG.encode]
    simp only [selectCall, scalarConditional, AIGExpression.select, conditional, runCode, registerCode,
      resultWire, resultGraph, pairFst_pair, pairSnd_pair, List.length_replicate, hWidth]
    have h := mkIf_correct (W := W) rightAig
      ⟨readRef rightAig condition, readRef rightAig left, readRef rightAig right⟩
      (by unfold PrimitiveRoom at hRoom; omega)
    rw [ternaryRequest, write_read_ref rightAig condition hc,
      write_read_ref rightAig left hl, write_read_ref rightAig right hr] at h
    simpa only [entryCode, writeRef, fanin_mk_value] using h
  · have hWire : resultWire (runCode (U := U) .bit W (condition, cAig)) = condition.val :=
      runCode_bit (U := U) W (condition, cAig)
    simp only [selectCall, hWire]
    rw [wordArguments_code old leftAig rightAig data left right condition.val hU
      (by unfold PrimitiveRoom at hRoom; omega)
      (register_values_fit rightAig left hRoom hl) (register_values_fit rightAig right hRoom hr)]
    exact hBackend.select W rightAig condition left right hRoom hc hl hr

end FairDivision.Optimization.UniformCompilerTemplate
