import Mathlib.Data.List.GetD
import ArithmeticPrograms.WordPrograms.UniformBooleanCallStep
import ArithmeticPrograms.CircuitCompiler.RationalAIGBooleanCallCorrectness

/-!
# Exact complete uniform Boolean-call construction

The proof follows the literal gate cursor. State clipping is removed from
canonical inputs by an explicit polynomial bound on every encoded state.
The final output vector is the native supplied circuit's actual references.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBooleanCall

open Complexity Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros UniformNatTable
open UniformCompilerTemplate FairDivision.FE

variable {K U W n o g : ℕ}

private theorem fraction_valid_frame {old new : AIG (Fin K)}
    (hp : AIG.IsPrefix old.decls new.decls) (r : FractionRegister U) (hr : ValidFraction old r) :
    ValidFraction new r :=
  ⟨hr.1.trans_le hp.size_le, fun i => (hr.2.1 i).trans_le hp.size_le,
    fun i => (hr.2.2 i).trans_le hp.size_le⟩

/-- Address validity requires no assumptions on Boolean values or circuit
scopedness. Every as-yet unused cell contains the existing false reference. -/
theorem native_prefix_valid (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (hi : ∀ i, ValidFraction aig (input i)) (k : ℕ) :
    ∀ j, validWire (RationalAIGBooleanCall.«prefix» C input k aig).2
      ((RationalAIGBooleanCall.«prefix» C input k aig).1 j) :=
  RationalAIGBooleanCall.prefix_valid C input aig hi k

theorem initialize_code (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (hC : UniformBooleanCircuitTable.Fits W C) :
    «initialize» (requestCode W C input aig) =
      stateCode W C input aig 0 (fun _ => RationalAIGBooleanCall.falseWire) := by
  have hg := (UniformBooleanCircuitTable.header_encode W C hC).2.1
  simp [«initialize», requestCode, stateCode, UniformVectorTable.produce_eq, hg,
    UniformVectorTable.addresses, RationalAIGBooleanCall.falseWire, UniformAIG.encode,
    List.ofFn_const]

/-- Iteration agrees with the complete actual native gate prefix. -/
theorem iterate_code (backend : WordBackend) (hBackend : backend.Correct)
    (C : BoolCircuit n o g) (input : Fin n → FractionRegister U) (aig : AIG (Fin K))
    (hC : UniformBooleanCircuitTable.Fits W C)
    (hInput : UniformFractionRegisters.Fits W (List.ofFn input))
    (hi : ∀ i, ValidFraction aig (input i))
    (hRoom : K + U + 2 * (aig.decls.size + 5 * primitiveBudget U * (g + 1) + 10) ≤ W)
    (k : ℕ) (hk : k ≤ g) :
    (step backend)^[k] («initialize» (requestCode W C input aig)) =
      let r := RationalAIGBooleanCall.«prefix» C input k aig
      stateCode W C input r.2 k r.1 := by
  have hG : g ≤ W := hC _ (by simp [UniformBooleanCircuitTable.values])
  induction k with
  | zero => simpa [RationalAIGBooleanCall.«prefix»] using initialize_code C input aig hC
  | succ k ih =>
      have hk' : k < g := by omega
      let old := RationalAIGBooleanCall.«prefix» C input k aig
      have hp := RationalAIGBooleanCall.prefix_prefix C input k aig
      have hs := RationalAIGBooleanCall.prefix_size C input k aig
      have hV := native_prefix_valid C input aig hi k
      have hSize : 2 * old.2.decls.size ≤ W := by
        change old.2.decls.size ≤ _ at hs
        nlinarith
      have hInput' : UniformFractionRegisters.Fits W (List.ofFn input) := hInput
      have hFit := UniformVectorTable.addresses_fit old.2 old.1 hSize hV
      rw [Function.iterate_succ_apply', ih (by omega)]
      rw [step_code backend hBackend C input old.2 old.1 ⟨k, hk'⟩ hC hInput' hG hFit
        (fun j => fraction_valid_frame hp _ (hi j)) hV (by
          change old.2.decls.size ≤ _ at hs; nlinarith)]
      simp [RationalAIGBooleanCall.«prefix», hk', old]

/-- Explicit length of the canonical persistent gate-loop state. -/
theorem stateCode_length (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (k : ℕ) (cell : Fin g → Wire) :
    (stateCode W C input aig k cell).length =
      4 * (UniformBooleanCircuitTable.encode W C).length +
      2 * (UniformFractionRegisters.encode W (List.ofFn input)).length +
      2 * (UniformAIG.encode W aig).length + 2 * k +
      (UniformVectorTable.encode W (UniformVectorTable.addresses cell)).length + 10 := by
  simp [stateCode, pair_length]
  ring

/-- The retained input already pays for its own tables and unary W. The
working graph has at most W nodes under the global room bound. -/
theorem canonical_state_cap (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig newAig : AIG (Fin K)) (k : ℕ) (cell : Fin g → Wire)
    (hG : g ≤ W) (hNew : newAig.decls.size ≤ W) (hk : k ≤ g) :
    (stateCode W C input newAig k cell).length ≤ cap (requestCode W C input aig) := by
  let z := requestCode W C input aig
  let T := z.length + 1
  have hTables : 2 * (UniformBooleanCircuitTable.encode W C).length +
      (UniformFractionRegisters.encode W (List.ofFn input)).length ≤ z.length := by
    simp [z, requestCode, pair_length]
    omega
  have hW : W ≤ z.length := by
    simp [z, requestCode, pair_length, UniformAIG.encoded_length]
    omega
  have hGraph : (UniformAIG.encode W newAig).length ≤ 2 * W + 2 + W * (1 + 4 * W) := by
    rw [UniformAIG.encoded_length]
    nlinarith
  have hVector : (UniformVectorTable.encode W (UniformVectorTable.addresses cell)).length =
      2 * W + 2 + W * (1 + g) := by simp [UniformVectorTable.encoded_length]
  have hT : 0 < T := by omega
  have hWT : W ≤ T := by omega
  have hGT : g ≤ T := hG.trans hWT
  have hK : k ≤ T := hk.trans hGT
  have hWW := Nat.mul_le_mul hWT hWT
  have hWG := Nat.mul_le_mul hWT hGT
  have hSquare : T ≤ T ^ 2 := Nat.le_self_pow (by decide) T
  have hEight : T ^ 2 ≤ T ^ 8 := Nat.pow_le_pow_right hT (by decide)
  have hLT : z.length ≤ T := by omega
  rw [stateCode_length]
  rw [hVector]
  unfold cap
  change _ ≤ 100000 * T ^ 8
  nlinarith only [hTables, hGraph, hWT, hK, hWW, hWG, hSquare, hEight, hLT, hT]

/-- No protected truncation occurs at any actual gate-prefix state. -/
theorem run_code (backend : WordBackend) (hBackend : backend.Correct)
    (C : BoolCircuit n o g) (input : Fin n → FractionRegister U) (aig : AIG (Fin K))
    (hC : UniformBooleanCircuitTable.Fits W C)
    (hInput : UniformFractionRegisters.Fits W (List.ofFn input))
    (hi : ∀ i, ValidFraction aig (input i))
    (hRoom : K + U + 2 * (aig.decls.size + 5 * primitiveBudget U * (g + 1) + 10) ≤ W) :
    run backend (requestCode W C input aig) =
      let r := RationalAIGBooleanCall.«prefix» C input g aig
      stateCode W C input r.2 g r.1 := by
  have hCount : count (requestCode W C input aig) = g := by
    simpa [count, requestCode] using (UniformBooleanCircuitTable.header_encode W C hC).2.1
  unfold run
  rw [UniformBoundedLoop.run_exact]
  · rw [hCount]
    exact iterate_code backend hBackend C input aig hC hInput hi hRoom g le_rfl
  · intro j hj
    rw [hCount] at hj
    rw [iterate_code backend hBackend C input aig hC hInput hi hRoom j hj]
    have hs := RationalAIGBooleanCall.prefix_size C input j aig
    have hG : g ≤ W := hC _ (by simp [UniformBooleanCircuitTable.values])
    apply canonical_state_cap C input aig _ j _ hG _ hj
    change (RationalAIGBooleanCall.«prefix» C input j aig).2.decls.size ≤ _ at hs
    nlinarith

/-- Final literal supplied output collection. -/
theorem finish_code (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (k : ℕ) (cell : Fin g → Wire)
    (hC : UniformBooleanCircuitTable.Fits W C) (hG : g ≤ W)
    (hc : ∀ v ∈ UniformVectorTable.addresses cell, v ≤ W) :
    finish (stateCode W C input aig k cell) =
      pair (UniformVectorTable.encode W (UniformVectorTable.addresses (fun i => cell (C.output i))))
        (UniformAIG.encode W aig) := by
  let z := stateCode W C input aig k cell
  have hGraph : graph z = UniformAIG.encode W aig := stateCode_graph C input aig k cell
  have hWidth : width (graph z) = W := by rw [hGraph]; simp [UniformAIG.encode]
  have hCount : UniformBooleanCircuitTable.outputs (circuit z) = o := by
    simpa [z, circuit, retained, stateCode] using (UniformBooleanCircuitTable.header_encode W C hC).2.2
  have hOutput (i : Fin o) : UniformBooleanCircuitTable.output (circuit z) i.val = (C.output i).val := by
    simpa [z, circuit, retained, stateCode] using UniformBooleanCircuitTable.output_encode W C hC i
  have hWire (j : Fin g) : UniformVectorTable.get (wires z) j.val = (cell j).val := by
    simpa [z, stateCode, wires, UniformCompilerTemplate.registerCode] using vectorCode_get cell hG hc j
  change finish z = _
  rw [finish, UniformVectorTable.produce_eq, hCount, hWidth, hGraph]
  apply congrArg (fun xs => pair (UniformVectorTable.encode W xs) (UniformAIG.encode W aig))
  apply List.ext_getElem
  · simp [UniformVectorTable.addresses]
  · intro i hi hj
    have hi' : i < o := by simpa using hi
    change (List.map (fun j => outputField (pair z (List.replicate j true))) (List.range o))[i] = _
    simp only [List.getElem_map, List.getElem_range, UniformVectorTable.addresses, List.getElem_ofFn,
      outputField, pairFst_pair, pairSnd_pair, List.length_replicate]
    rw [hOutput ⟨i, hi'⟩]
    exact hWire (C.output ⟨i, hi'⟩)

/-- Complete exact source/native construction agreement for one Boolean
call, with the concrete all-word FP source already proved in UniformBooleanCall. -/
theorem compile_correct (backend : WordBackend) (hBackend : backend.Correct)
    (C : BoolCircuit n o g) (input : Fin n → FractionRegister U) (aig : AIG (Fin K))
    (hC : UniformBooleanCircuitTable.Fits W C)
    (hInput : UniformFractionRegisters.Fits W (List.ofFn input))
    (hi : ∀ i, ValidFraction aig (input i))
    (hRoom : K + U + 2 * (aig.decls.size + 5 * primitiveBudget U * (g + 1) + 10) ≤ W) :
    compile backend (requestCode W C input aig) =
      let r := RationalAIGBooleanCall.compile C input aig
      pair (UniformVectorTable.encode W (UniformVectorTable.addresses r.1)) (UniformAIG.encode W r.2) := by
  unfold compile
  rw [run_code backend hBackend C input aig hC hInput hi hRoom]
  let r := RationalAIGBooleanCall.«prefix» C input g aig
  have hg : g ≤ W := hC _ (by simp [UniformBooleanCircuitTable.values])
  have hs := RationalAIGBooleanCall.prefix_size C input g aig
  have hFit := UniformVectorTable.addresses_fit (W := W) r.2 r.1 (by
    change r.2.decls.size ≤ _ at hs; nlinarith) (native_prefix_valid C input aig hi g)
  exact finish_code C input r.2 g r.1 hC hg hFit

end FairDivision.Optimization.UniformBooleanCall
