import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolGateMemoryCore
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Mathlib.Tactic

/-!
# Fixed three-column store for any represented Boolean circuit

This reuses the existing physical three-store command and its generic
one-column prefix lemma. It is the intended final store for unary,
corrected, and parallel gate producers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolGateStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerGenericBoolGateMemory
open MarketTagArrayPrefix

def genericKindWords
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates) : List ℕ :=
  List.ofFn (fun i : Fin gates => boolKind (Q.gate i))

def genericFirstOperandWords
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates) : List ℕ :=
  List.ofFn (fun i : Fin gates =>
    boolFirstOperand (Q.gate i))

def genericSecondOperandWords
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates) : List ℕ :=
  List.ofFn (fun i : Fin gates =>
    boolSecondOperand (Q.gate i))

def GenericBoolGatePrefixes
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : ℕ) (σ : Env) : Prop :=
  PrefixFilled (genericKindWords Q)
    (σ.arrs "raw.kind") i ∧
  PrefixFilled (genericFirstOperandWords Q)
    (σ.arrs "raw.arg0") i ∧
  PrefixFilled (genericSecondOperandWords Q)
    (σ.arrs "raw.arg1") i

theorem storeGenericBoolGateTriple_spec
    {inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : Fin gates)
    (hB : 7 < B)
    (hinputs : inputs < B)
    (hgates : gates < B) :
    Spec B
      (fun σ =>
        GenericBoolGateRegisters Q i σ ∧
        GenericBoolGatePrefixes Q i.val σ)
      storeRawGateTriple
      (fun σ τ =>
        GenericBoolGatePrefixes Q (i.val + 1) τ ∧
        GenericBoolGateRegisters Q i τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      9 := by
  intro σ ⟨⟨hindex, hkind, harg0, harg1⟩,
    hkindPrefix, harg0Prefix, harg1Prefix⟩
  let g := Q.gate i
  have hkB : boolKind g < B :=
    (boolKind_lt_seven g).trans (by omega)
  obtain ⟨ha0B, ha1B⟩ :=
    boolOperands_bounded g hinputs hgates (by omega)
  have hlenKind : (genericKindWords Q).length < B := by
    simpa [genericKindWords] using hgates
  have hlenArg0 : (genericFirstOperandWords Q).length < B := by
    simpa [genericFirstOperandWords] using hgates
  have hlenArg1 : (genericSecondOperandWords Q).length < B := by
    simpa [genericSecondOperandWords] using hgates
  have hKindIndex : i.val < (genericKindWords Q).length := by
    simpa [genericKindWords] using i.isLt
  have hArg0Index : i.val < (genericFirstOperandWords Q).length := by
    simpa [genericFirstOperandWords] using i.isLt
  have hArg1Index : i.val < (genericSecondOperandWords Q).length := by
    simpa [genericSecondOperandWords] using i.isLt
  have hcellKind : (genericKindWords Q)[i.val] = boolKind g := by
    simp [genericKindWords, g]
  have hcellArg0 : (genericFirstOperandWords Q)[i.val] =
      boolFirstOperand g := by
    simp [genericFirstOperandWords, g]
  have hcellArg1 : (genericSecondOperandWords Q)[i.val] =
      boolSecondOperand g := by
    simp [genericSecondOperandWords, g]
  obtain ⟨υ, hrKind, hprefixKindυ,
    hindexυ, hinυ, houtυ⟩ :=
    storeColumn_run B i.val (boolKind g)
      "raw.kind" "source.kind" (genericKindWords Q) σ
      hlenKind (by simpa [genericKindWords] using i.isLt)
      hkB hcellKind hindex hkind hkindPrefix
  have harg0υ : υ.vars "source.arg0" =
      boolFirstOperand g := by
    rw [hrKind.frame_var "source.arg0" (by decide)]
    exact harg0
  have harg1υ : υ.vars "source.arg1" =
      boolSecondOperand g := by
    rw [hrKind.frame_var "source.arg1" (by decide)]
    exact harg1
  have hprefixArg0υ : PrefixFilled
      (genericFirstOperandWords Q) (υ.arrs "raw.arg0") i.val := by
    rw [hrKind.frame_arr "raw.arg0" (by decide)]
    exact harg0Prefix
  have hprefixArg1υ : PrefixFilled
      (genericSecondOperandWords Q) (υ.arrs "raw.arg1") i.val := by
    rw [hrKind.frame_arr "raw.arg1" (by decide)]
    exact harg1Prefix
  obtain ⟨θ, hrArg0, hprefixArg0θ,
    hindexθ, hinθ, houtθ⟩ :=
    storeColumn_run B i.val (boolFirstOperand g)
      "raw.arg0" "source.arg0" (genericFirstOperandWords Q) υ
      hlenArg0 (by simpa [genericFirstOperandWords] using i.isLt)
      ha0B hcellArg0 hindexυ harg0υ hprefixArg0υ
  have harg1θ : θ.vars "source.arg1" =
      boolSecondOperand g := by
    rw [hrArg0.frame_var "source.arg1" (by decide)]
    exact harg1υ
  have hprefixKindθ : PrefixFilled
      (genericKindWords Q) (θ.arrs "raw.kind") (i.val + 1) := by
    rw [hrArg0.frame_arr "raw.kind" (by decide)]
    exact hprefixKindυ
  have hprefixArg1θ : PrefixFilled
      (genericSecondOperandWords Q) (θ.arrs "raw.arg1") i.val := by
    rw [hrArg0.frame_arr "raw.arg1" (by decide)]
    exact hprefixArg1υ
  obtain ⟨τ, hrArg1, hprefixArg1τ,
    hindexτ, hinτ, houtτ⟩ :=
    storeColumn_run B i.val (boolSecondOperand g)
      "raw.arg1" "source.arg1" (genericSecondOperandWords Q) θ
      hlenArg1 (by simpa [genericSecondOperandWords] using i.isLt)
      ha1B hcellArg1 hindexθ harg1θ hprefixArg1θ
  have hprefixKindτ : PrefixFilled
      (genericKindWords Q) (τ.arrs "raw.kind") (i.val + 1) := by
    rw [hrArg1.frame_arr "raw.kind" (by decide)]
    exact hprefixKindθ
  have hprefixArg0τ : PrefixFilled
      (genericFirstOperandWords Q) (τ.arrs "raw.arg0")
        (i.val + 1) := by
    rw [hrArg1.frame_arr "raw.arg0" (by decide)]
    exact hprefixArg0θ
  have hregistersτ : GenericBoolGateRegisters Q i τ := by
    refine ⟨hindexτ, ?_, ?_, ?_⟩
    · rw [hrArg1.frame_var "source.kind" (by decide),
        hrArg0.frame_var "source.kind" (by decide),
        hrKind.frame_var "source.kind" (by decide)]
      exact hkind
    · rw [hrArg1.frame_var "source.arg0" (by decide),
        hrArg0.frame_var "source.arg0" (by decide),
        hrKind.frame_var "source.arg0" (by decide)]
      exact harg0
    · rw [hrArg1.frame_var "source.arg1" (by decide),
        hrArg0.frame_var "source.arg1" (by decide),
        hrKind.frame_var "source.arg1" (by decide)]
      exact harg1
  refine ⟨τ, ?_, ⟨hprefixKindτ,
    hprefixArg0τ, hprefixArg1τ⟩,
    hregistersτ, ?_, ?_⟩
  · simpa [storeRawGateTriple] using
      hrKind.seq (hrArg0.seq hrArg1)
  · exact hinτ.trans (hinθ.trans hinυ)
  · exact houtτ.trans (houtθ.trans houtυ)

/-- A completely filled generic triple prefix is the exact represented
Boolean gate array. -/
theorem genericBoolGatePrefixes_finish
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env)
    (h : GenericBoolGatePrefixes Q gates σ) :
    GenericBoolGateArrays Q σ := by
  rcases h with ⟨hk, ha0, ha1⟩
  refine ⟨?_, ?_, ?_⟩
  · exact PrefixFilled.finish _ _
      (by simpa [genericKindWords] using hk)
  · exact PrefixFilled.finish _ _
      (by simpa [genericFirstOperandWords] using ha0)
  · exact PrefixFilled.finish _ _
      (by simpa [genericSecondOperandWords] using ha1)

/-- Empty used prefixes require only capacity for each destination
column. -/
theorem genericBoolGatePrefixes_zero
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (σ : Env)
    (hk : (σ.arrs "raw.kind").length = gates)
    (ha0 : (σ.arrs "raw.arg0").length = gates)
    (ha1 : (σ.arrs "raw.arg1").length = gates) :
    GenericBoolGatePrefixes Q 0 σ := by
  refine ⟨?_, ?_, ?_⟩
  · exact PrefixFilled.zero _ _
      (by simpa [genericKindWords] using hk)
  · exact PrefixFilled.zero _ _
      (by simpa [genericFirstOperandWords] using ha0)
  · exact PrefixFilled.zero _ _
      (by simpa [genericSecondOperandWords] using ha1)

end StrongSpernerGenericBoolGateStoreRAM
end FairDivision.FE.Hardness
