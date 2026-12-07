import Mathlib.Data.List.GetD
import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramFrames

/-! Exact literal zero-register initialization of the actual program source. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler

open FairDivision.Optimization Complexity Std.Sat AIGRawBuilder AIGExpression
open RationalAIGMacros RationalCircuitProgram UniformNatTable UniformRationalProgramTable
open Std.Tactic.BVDecide.BVExpr.bitblast

variable {K U W N gs gp inputs outputs : ℕ}

/-- The native zero macro does not append a graph node: every field is an
existing constant reference. -/
theorem native_initial_graph {cellCount : ℕ} (aig : AIG (Fin K)) :
    (RationalAIGProgram.initial (w := U) (cells := cellCount) aig).2 = aig := rfl

theorem native_initial_row {cellCount : ℕ} (aig : AIG (Fin K)) (j : Fin cellCount)
    (column : ℕ) (hc : column < 1 + 2 * U) :
    (UniformFractionRegisters.rowFields ((RationalAIGProgram.initial (w := U) aig).1 j)).getD column 0 =
      if column = 1 + U then 1 else 0 := by
  let numerator := writeWord (blastConst aig (BitVec.ofNat U 0))
  let denominator := writeWord (blastConst aig (BitVec.ofNat U 1))
  have hRegister : (RationalAIGProgram.initial (w := U) aig).1 j =
      ⟨writeRef (aig.mkConstCached false), numerator, denominator⟩ := rfl
  rw [hRegister]
  unfold UniformFractionRegisters.rowFields
  by_cases h0 : column = 0
  · subst column
    rw [List.getD_cons_zero, ite_eq_right (by omega)]
    simp [AIG.mkConstCached, writeRef, UniformAIG.fanin_mk_value]
  have hTail : ∀ first : ℕ, ∀ remaining : List ℕ,
      (first :: remaining).getD column 0 = remaining.getD (column - 1) 0 := by
    intro first remaining
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, column = i + 1 := ⟨column - 1, by omega⟩
    simp
  rw [hTail]
  by_cases hNum : column < 1 + U
  · have hi : column - 1 < U := by omega
    have hZero := UniformCompilerTemplate.constant_word_address (U := U) aig 0 ⟨column - 1, hi⟩
    rw [List.getD_append _ _ _ _ (by simpa using hi), UniformVectorTable.addresses_getD _ ⟨column - 1, hi⟩]
    simpa [numerator, show column ≠ 1 + U by omega] using hZero
  · have hi : column - 1 - U < U := by omega
    have hOne := UniformCompilerTemplate.constant_word_address (U := U) aig 1 ⟨column - 1 - U, hi⟩
    have hBit : (decide (1 / 2 ^ (column - 1 - U) % 2 = 1)).toNat =
        if column = 1 + U then 1 else 0 := by
      rw [← Nat.testBit_eq_decide_div_mod_eq]
      by_cases heq : column = 1 + U
      · simp [heq]
      · have hne : column - 1 - U ≠ 0 := by omega
        have hFalse : Nat.testBit 1 (column - 1 - U) = false :=
          Bool.eq_false_iff.mpr (fun h => hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
        simp [hFalse, heq]
    rw [List.getD_append_right _ _ _ _ (by simp; omega), UniformVectorTable.addresses_length,
      UniformVectorTable.addresses_getD _ ⟨column - 1 - U, hi⟩]
    exact hOne.trans hBit

/-- Literal canonical zero bank agrees with the complete native table. -/
theorem zeroBank_code (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (word source : Word) (h : Describes C p word) (input : Fin inputs → FractionRegister U)
    (aig : AIG (Fin K)) (hInputFit : UniformFractionRegisters.Fits W (List.ofFn input)) :
    zeroBank (requestCode source word W input aig) =
      UniformFractionRegisters.encode W
        (List.ofFn (RationalAIGProgram.initial (w := U) (cells := p.cells) aig).1) := by
  have hU : U ≤ W := hInputFit _ (by simp [UniformFractionRegisters.fields])
  have hURead : UniformFractionRegisters.bitWidth
      (requestInputs (requestCode source word W input aig)) = U := by
    simp [requestInputs, requestCode, UniformFractionRegisters.bitWidth,
      UniformFractionRegisters.encode, UniformFractionRegisters.fields,
      UniformNatTable.slot_encode, min_eq_left hU]
  have hCount : UniformRationalProgramTable.cells (program (requestCode source word W input aig)) = p.cells := by
    simpa [program, requestCode] using h.cells_eq
  have hWidth : width (requestGraph (requestCode source word W input aig)) = W := by
    simp [requestGraph, requestCode, UniformAIG.encode]
  unfold zeroBank UniformFractionRegisters.encode
  refine Eq.trans (UniformNatTable.produce_eq_encode _ _ _ _
    (UniformFractionRegisters.fields
      (List.ofFn (RationalAIGProgram.initial (w := U) (cells := p.cells) aig).1)) ?_ ?_) ?_
  · simp [hURead, hCount, UniformFractionRegisters.fields_length]
  · intro i hi
    simp only [zeroField, pairFst_pair, pairSnd_pair, List.length_replicate, hURead, hCount]
    by_cases h0 : i = 0
    · subst i; simp [UniformFractionRegisters.fields]
    by_cases h1 : i = 1
    · subst i; simp [UniformFractionRegisters.fields]
    have hi' : i - 2 < (1 + 2 * U) * p.cells := by
      change i < 2 + (1 + 2 * UniformFractionRegisters.bitWidth
        (requestInputs (requestCode source word W input aig))) *
        UniformRationalProgramTable.cells (program (requestCode source word W input aig)) at hi
      rw [hURead, hCount] at hi
      omega
    have hRow : (i - 2) / (1 + 2 * U) < p.cells :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hi')
    have hColumn : (i - 2) % (1 + 2 * U) < 1 + 2 * U := Nat.mod_lt _ (by omega)
    have hDivision := Nat.mod_add_div (i - 2) (1 + 2 * U)
    simp only [UniformFractionRegisters.fields, h0, h1, ite_false]
    rw [List.getD_append_right _ _ 0 _ (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    conv_rhs => rw [show i - 2 = (1 + 2 * U) * ((i - 2) / (1 + 2 * U)) +
      (i - 2) % (1 + 2 * U) by omega]
    rw [UniformFractionRegisters.flatMap_row_getD _ _ _ (by simpa using hRow) hColumn]
    simpa using (native_initial_row (U := U) aig ⟨(i - 2) / (1 + 2 * U), hRow⟩
      ((i - 2) % (1 + 2 * U)) hColumn).symm
  · rw [hWidth]

theorem initialize_code (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (word source : Word) (h : Describes C p word) (input : Fin inputs → FractionRegister U)
    (aig : AIG (Fin K)) (hInputFit : UniformFractionRegisters.Fits W (List.ofFn input)) :
    «initialize» (requestCode source word W input aig) =
      let r := RationalAIGProgram.«prefix» p.program input 0 aig
      stateCode source word W input r.2 0 r.1 := by
  rw [«initialize», zeroBank_code C p word source h input aig hInputFit]
  simp [requestCode, stateCode, pointers, program, requestInputs, requestGraph,
    RationalAIGProgram.«prefix», native_initial_graph]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler
