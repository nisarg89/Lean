import ArithmeticPrograms.WordPrograms.UniformBooleanCallFrames

/-! Exact one-gate construction and shared-address replacement. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBooleanCall

open Complexity Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros UniformNatTable
open UniformCompilerTemplate FairDivision.FE

variable {K U W n o g : ℕ}

theorem GateMetadata.native_valid (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (cell : Fin g → Wire) (k : Fin g) (data : Word)
    (h : GateMetadata C input cell k data) (aig : AIG (Fin K))
    (hi : ∀ i, ValidFraction aig (input i)) (hc : ∀ i, validWire aig (cell i)) :
    ((UniformBooleanGateCompiler.template
      ((UniformBooleanCircuitTable.gateFields (C.gate k)).getD 0 0)).native U data).Valid aig := by
  cases hg : C.gate k with
  | input j =>
      have hVec : (fun i : Fin U => AIG.Fanin.ofRaw (slot data (3 + i.val))) =
          (input j).numerator := by funext i; rw [h.input j hg i]
      simp only [hg, UniformBooleanCircuitTable.gateFields, List.getD_cons_zero,
        UniformBooleanGateCompiler.template, UniformBooleanGateCompiler.inputTemplate,
        Template.native, Number.literal, hVec, Expr.Valid, Expr.Reads]
      exact ⟨⟨(hi j).2.1, fun i => (wordValue_bit aig (fun _ => false) _ i).symm⟩, trivial⟩
  | constant b =>
      have hL : slot data 1 = b.toNat := by simpa [hg] using h.left
      cases b <;>
        simp [UniformBooleanCircuitTable.gateFields, UniformBooleanGateCompiler.template,
          UniformBooleanGateCompiler.constantTemplate, Template.native, Number.literal,
          hL, Expr.Valid, Expr.Reads, RepresentsBit, validWire] <;>
        exact aig.hzero
  | negate i =>
      have hL : slot data 1 = (cell i).val := by simpa [hg] using h.left
      simp only [hg, UniformBooleanCircuitTable.gateFields, List.getD_cons_zero,
        UniformBooleanGateCompiler.template, UniformBooleanGateCompiler.negateTemplate,
        Template.native, Number.literal, hL, Expr.Valid, Expr.Reads]
      exact ⟨hc i, rfl⟩
  | conj i j | disj i j | exclusiveOr i j =>
      have hL : slot data 1 = (cell i).val := by simpa [hg] using h.left
      have hR : slot data 2 = (cell j).val := by simpa [hg] using h.right
      simp only [hg, UniformBooleanCircuitTable.gateFields, List.getD_cons_zero,
        UniformBooleanGateCompiler.template, UniformBooleanGateCompiler.andTemplate,
        UniformBooleanGateCompiler.orTemplate, UniformBooleanGateCompiler.xorTemplate,
        Template.native, Number.literal, hL, hR, Expr.Valid, Expr.Reads]
      exact ⟨⟨hc i, rfl⟩, ⟨hc j, rfl⟩⟩

theorem gate_reply_correct (backend : WordBackend) (hBackend : backend.Correct)
    (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (cell : Fin g → Wire) (k : Fin g)
    (hC : UniformBooleanCircuitTable.Fits W C)
    (hInput : UniformFractionRegisters.Fits W (List.ofFn input))
    (hG : g ≤ W) (hCells : ∀ v ∈ UniformVectorTable.addresses cell, v ≤ W)
    (hi : ∀ i, ValidFraction aig (input i)) (hc : ∀ i, validWire aig (cell i))
    (hRoom : K + U + 2 * (aig.decls.size + 5 * primitiveBudget U + 10) ≤ W) :
    UniformBooleanGateCompiler.compile backend preparedTag
      (prepare (stateCode W C input aig k.val cell)) =
        UniformCompilerTemplate.runCode .bit W
          ((RationalAIGBooleanCall.gateExpr input cell (C.gate k)).compile aig) := by
  let z := stateCode W C input aig k.val cell
  let data := pairSnd (prepare z)
  let gateTag := (UniformBooleanCircuitTable.gateFields (C.gate k)).getD 0 0
  have hm := state_metadata C input aig cell k hC hInput hG hCells
  have hPrepare : prepare z = pair (UniformAIG.encode W aig) data := by simp [data, prepare, z, stateCode, graph]
  have hTag : preparedTag (prepare z) = gateTag := by
    change slot (pairSnd (prepare z)) (3 + wordWidth (pairSnd (prepare z))) = gateTag
    rw [hm.bitWidth]
    exact hm.tag
  have hNodes := Nat.mul_le_mul_left (primitiveBudget U)
    (UniformBooleanGateCompiler.template_size gateTag)
  have hCompile := (UniformBooleanGateCompiler.template gateTag).compile_correct
    (W := W) backend hBackend aig data hm.bitWidth (hm.native_valid C input cell k data aig hi hc) (by
      rw [Nat.mul_comm 5] at hRoom
      omega)
  have hNative := UniformBooleanGateCompiler.native_gate_compile (C.gate k) input cell data
    hm.bitWidth hm.left hm.right hm.input aig
  calc
    _ = (UniformBooleanGateCompiler.template (preparedTag (prepare z))).compile backend (prepare z) :=
      UniformBooleanGateCompiler.compile_eq backend preparedTag (prepare z)
    _ = (UniformBooleanGateCompiler.template gateTag).compile backend
        (pair (UniformAIG.encode W aig) data) :=
      congrArg₂ (fun t p => (UniformBooleanGateCompiler.template t).compile backend p) hTag hPrepare
    _ = _ := hCompile
    _ = _ := congrArg (runCode .bit W) hNative

private theorem addresses_update (cell : Fin g → Wire) (k : Fin g) (wire : Wire) :
    UniformVectorTable.addresses (Function.update cell k wire) =
      (UniformVectorTable.addresses cell).set k.val wire.val := by
  apply List.ext_getElem
  · simp [UniformVectorTable.addresses]
  · intro i hi hj
    have hi' : i < g := by simpa [UniformVectorTable.addresses] using hi
    by_cases h : (⟨i, hi'⟩ : Fin g) = k
    · subst k; simp [UniformVectorTable.addresses, List.getElem_set]
    · have hv : i ≠ k.val := fun heq => h (Fin.ext heq)
      simp [UniformVectorTable.addresses, Function.update_of_ne h, List.getElem_set, Ne.symm hv]

/-- Exact one-step state, including the cursor, graph/cache, and all retained
references. The source loop performs the same gate operation as native code. -/
theorem step_code (backend : WordBackend) (hBackend : backend.Correct)
    (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (cell : Fin g → Wire) (k : Fin g)
    (hC : UniformBooleanCircuitTable.Fits W C)
    (hInput : UniformFractionRegisters.Fits W (List.ofFn input))
    (hG : g ≤ W) (hCells : ∀ v ∈ UniformVectorTable.addresses cell, v ≤ W)
    (hi : ∀ i, ValidFraction aig (input i)) (hc : ∀ i, validWire aig (cell i))
    (hRoom : K + U + 2 * (aig.decls.size + 5 * primitiveBudget U + 10) ≤ W) :
    let reply := (RationalAIGBooleanCall.gateExpr input cell (C.gate k)).compile aig
    step backend (stateCode W C input aig k.val cell) =
      stateCode W C input reply.2 (k.val + 1) (Function.update cell k reply.1) := by
  let reply := (RationalAIGBooleanCall.gateExpr input cell (C.gate k)).compile aig
  change _ = stateCode W C input reply.2 (k.val + 1) (Function.update cell k reply.1)
  have hReply : UniformBooleanGateCompiler.compile backend preparedTag
      (prepare (stateCode W C input aig k.val cell)) = runCode .bit W reply :=
    gate_reply_correct backend hBackend C input aig cell k hC hInput hG hCells hi hc hRoom
  unfold step
  rw [hReply]
  simp only [stateCode, retained, wires, cursor, pairFst_pair, pairSnd_pair,
    List.length_replicate, UniformCompilerTemplate.runCode_graph,
    UniformCompilerTemplate.runCode, UniformCompilerTemplate.registerCode, UniformAIG.resultGraph]
  rw [UniformVectorTable.update_encode W (UniformVectorTable.addresses cell) k.val reply.1.val
    (by simpa using hG) hCells, addresses_update cell k (show Wire from reply.1)]

end FairDivision.Optimization.UniformBooleanCall
