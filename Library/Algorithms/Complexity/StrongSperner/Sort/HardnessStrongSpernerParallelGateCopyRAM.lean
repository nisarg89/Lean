import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateLoadRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelGateAddressRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelOperandShiftRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolGateStoreRAM
import Mathlib.Tactic

/-!
# One fixed physical parallel Boolean gate copy

This command reads a corrected unary gate from its immutable label
bank, computes the copy-major destination, shifts referenced input or
gate addresses, and stores the exact triple in the expanded raw bank.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelGateCopyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerParallelGateAddressRAM
open StrongSpernerParallelOperandShiftRAM
open StrongSpernerParallelNumericGateArrays
open StrongSpernerGenericBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory

def copyOneParallelBoolGate : Com :=
  .seq loadLabelBooleanGate
    (.seq prepareParallelGateAddress
      (.seq shiftParallelOperands
        storeRawGateTriple))

theorem copyOneParallelBoolGate_spec
    {K inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (copy : Fin K) (i : Fin gates)
    (hB : 9 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hKinputs : K * inputs < B)
    (hKgates : K * gates < B)
    (hinputOffsetB : inputs * copy.val < B)
    (hgateOffsetB : gates * copy.val < B)
    (hinputSumB :
      boolFirstOperand (Q.gate i) +
        inputs * copy.val < B)
    (hgateSum0B :
      boolFirstOperand (Q.gate i) +
        gates * copy.val < B)
    (hgateSum1B :
      boolSecondOperand (Q.gate i) +
        gates * copy.val < B) :
    let P := parallelBoolCircuit K Q
    let address := finProdFinEquiv (copy, i)
    Spec B
      (fun σ =>
        LabelBoolGateArrays Q σ ∧
        σ.vars "parallel.copy" = copy.val ∧
        σ.vars "parallel.gate.i" = i.val ∧
        σ.vars "label.input.count" = inputs ∧
        σ.vars "label.gate.count" = gates ∧
        GenericBoolGatePrefixes P address.val σ)
      copyOneParallelBoolGate
      (fun σ τ =>
        LabelBoolGateArrays Q τ ∧
        GenericBoolGatePrefixes P
          (address.val + 1) τ ∧
        τ.vars "parallel.copy" = copy.val ∧
        τ.vars "parallel.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (9 + 12 + 20 + 9) := by
  dsimp
  intro σ ⟨hlabelσ, hcopyσ, hiσ,
    hinputsσ, hgatesσ, hprefixσ⟩
  let P := parallelBoolCircuit K Q
  let address : Fin (K * gates) :=
    finProdFinEquiv (copy, i)
  obtain ⟨υ, hrLoad, hregυ,
    hlabelυ, hinυ, houtυ⟩ :=
    (loadLabelBoolGate_spec Q i
      (by omega) hinputs hgates) σ
      ⟨hlabelσ, hiσ⟩
  have hcountInputsυ :
      υ.vars "label.input.count" = inputs := by
    rw [hrLoad.frame_var "label.input.count"
      (by decide)]
    exact hinputsσ
  have hcountGatesυ :
      υ.vars "label.gate.count" = gates := by
    rw [hrLoad.frame_var "label.gate.count"
      (by decide)]
    exact hgatesσ
  have hcopyυ : υ.vars "parallel.copy" =
      copy.val := by
    rw [hrLoad.frame_var "parallel.copy"
      (by decide)]
    exact hcopyσ
  have hprefixυ : GenericBoolGatePrefixes P
      address.val υ := by
    rcases hprefixσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hrLoad.frame_arr "raw.kind" (by decide)]
      exact hk
    · rw [hrLoad.frame_arr "raw.arg0" (by decide)]
      exact ha0
    · rw [hrLoad.frame_arr "raw.arg1" (by decide)]
      exact ha1
  have hCopyB : copy.val < B :=
    copy.isLt.trans ((Nat.le_mul_of_pos_right K ((Nat.zero_le i.val).trans_lt i.isLt)).trans_lt hKgates)
  obtain ⟨θ, hrAddress, hinputOffsetθ,
    hgateOffsetθ, haddressθ,
    hiθ, hcopyθ, harrθ,
    hinθ, houtθ⟩ :=
    (prepareParallelGateAddress_spec B inputs gates
      copy.val i.val hinputs hgates
      hCopyB
      (i.isLt.trans hgates)
      hinputOffsetB hgateOffsetB
      (address.isLt.trans hKgates)) υ
      ⟨hcountInputsυ, hcountGatesυ,
        hcopyυ, hregυ.1⟩
  have hkindθ : θ.vars "source.kind" =
      boolKind (Q.gate i) := by
    rw [hrAddress.frame_var "source.kind"
      (by decide)]
    exact hregυ.2.1
  have harg0θ : θ.vars "source.arg0" =
      boolFirstOperand (Q.gate i) := by
    rw [hrAddress.frame_var "source.arg0"
      (by decide)]
    exact hregυ.2.2.1
  have harg1θ : θ.vars "source.arg1" =
      boolSecondOperand (Q.gate i) := by
    rw [hrAddress.frame_var "source.arg1"
      (by decide)]
    exact hregυ.2.2.2
  have hprefixθ : GenericBoolGatePrefixes P
      address.val θ := by
    simpa [GenericBoolGatePrefixes, harrθ]
      using hprefixυ
  have hkindB : boolKind (Q.gate i) < 7 :=
    boolKind_lt_seven _
  obtain ⟨lambdaState, hrShift, hkindAfter,
    harg0After, harg1After, harrAfter,
    hinAfter, houtAfter⟩ :=
    (shiftParallelOperands_spec B inputs gates
      copy.val (boolKind (Q.gate i))
      (boolFirstOperand (Q.gate i))
      (boolSecondOperand (Q.gate i))
      (by omega) hkindB
      (by cases Q.gate i <;> simp [boolKind, boolFirstOperand])
      (by cases Q.gate i <;> simp [boolKind, boolSecondOperand])
      (boolOperands_bounded (Q.gate i)
        hinputs hgates (by omega)).1
      (boolOperands_bounded (Q.gate i)
        hinputs hgates (by omega)).2
      hinputOffsetB hgateOffsetB
      hinputSumB hgateSum0B hgateSum1B)
      θ ⟨hkindθ, harg0θ, harg1θ,
        hinputOffsetθ, hgateOffsetθ⟩
  have haddressAfter : lambdaState.vars "raw.gate.i" =
      address.val := by
    rw [hrShift.frame_var "raw.gate.i"
      (by decide), haddressθ]
    exact finProdFinEquiv_numeric copy i |>.symm
  have hprefixAfter : GenericBoolGatePrefixes P
      address.val lambdaState := by
    simpa [GenericBoolGatePrefixes, harrAfter]
      using hprefixθ
  obtain ⟨hkindP, harg0P, harg1P⟩ :=
    parallelBoolCircuit_columns Q copy i
  have hregP : GenericBoolGateRegisters P
      address lambdaState := by
    refine ⟨haddressAfter, ?_, ?_, ?_⟩
    · simpa [P, address] using
        hkindAfter.trans hkindP.symm
    · simpa [P, address] using
        harg0After.trans harg0P.symm
    · simpa [P, address] using
        harg1After.trans harg1P.symm
  obtain ⟨τ, hrStore, hprefixτ,
    _, hinτ, houtτ⟩ :=
    (storeGenericBoolGateTriple_spec P address
      (by omega) hKinputs hKgates)
      lambdaState ⟨hregP, hprefixAfter⟩
  have hlabelτ : LabelBoolGateArrays Q τ := by
    rcases hlabelυ with ⟨hk, ha0, ha1⟩
    have hlabelAfter : LabelBoolGateArrays Q lambdaState := by
      simpa [LabelBoolGateArrays,
        harrAfter, harrθ] using
        (show LabelBoolGateArrays Q υ
          from ⟨hk, ha0, ha1⟩)
    rcases hlabelAfter with ⟨hkAfter, ha0After, ha1After⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hrStore.frame_arr "label.kind"
        (by decide)]
      exact hkAfter
    · rw [hrStore.frame_arr "label.arg0"
        (by decide)]
      exact ha0After
    · rw [hrStore.frame_arr "label.arg1"
        (by decide)]
      exact ha1After
  have hcopyτ : τ.vars "parallel.copy" =
      copy.val := by
    rw [hrStore.frame_var "parallel.copy"
      (by decide),
      hrShift.frame_var "parallel.copy"
        (by decide)]
    exact hcopyθ
  have hiτ : τ.vars "parallel.gate.i" =
      i.val := by
    rw [hrStore.frame_var "parallel.gate.i"
      (by decide),
      hrShift.frame_var "parallel.gate.i"
        (by decide)]
    exact hiθ
  exact ⟨τ,
    by simpa [copyOneParallelBoolGate]
      using hrLoad.seq
        (hrAddress.seq (hrShift.seq hrStore)),
    hlabelτ, hprefixτ, hcopyτ, hiτ,
    by rw [hinτ, hinAfter, hinθ, hinυ],
    by rw [houtτ, houtAfter, houtθ, houtυ]⟩

end StrongSpernerParallelGateCopyRAM
end FairDivision.FE.Hardness
