import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicSourceTable
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitPrefixExtension
import Mathlib.Tactic

/-!
# The canonical source-table producer emits actual well-scoped FE circuits

Every public word gives the same explicitly sized successor/predecessor
circuits as its finite table. Raw invalid references point to the initial
false gate, and scalar-invalid outputs are false. The proofs below establish
address bounds and literal gate-field agreement; no source promise is needed
for circuit scoping.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PublicSourceScoped

open PublicSourceTable PublicSourceReaders
open Complexity
open GameTheory.Complexity.Backend

abbrev Word := List Bool

theorem scalarCode_context_length_le (source : Word) (side : Bool) (output : ℕ) :
    (scalarCode (context source side output)).length ≤ source.length := by
  rw [scalarCode_context]
  have hSuffix := indexedSuffix_length_le pairSnd pairSnd_length_le
    (if side then pairSnd (pairSnd source) else pairFst (pairSnd source)) output
  have hFst := pairFst_length_le (pairSnd^[output]
    (if side then pairSnd (pairSnd source) else pairFst (pairSnd source)))
  change (pairFst (pairSnd^[output]
    (if side then pairSnd (pairSnd source) else pairFst (pairSnd source)))).length ≤ source.length
  apply hFst.trans (hSuffix.trans _)
  cases side
  · exact (pairFst_length_le (pairSnd source)).trans (pairSnd_length_le source)
  · exact (pairSnd_length_le (pairSnd source)).trans (pairSnd_length_le source)

theorem count_context_le (source : Word) (side : Bool) (output : ℕ) :
    PublicSourceReaders.count (context source side output) ≤ source.length := by
  have hCount := circuitUnaryPrefix_length_le (rawCode (context source side output))
  have hTail : (rawCode (context source side output)).length ≤ (scalarCode (context source side output)).length := by
    simp [rawCode]
  exact hCount.trans (hTail.trans (scalarCode_context_length_le source side output))

theorem count_scalarContext_le (source : Word) (side : Bool) (gate : ℕ) :
    PublicSourceReaders.count (scalarContext source side gate) ≤ source.length :=
  count_context_le source side (PublicSourceTable.outputIndex source gate)

/-- Exact division/remainder identity for each physical scalar block. -/
theorem gate_decomposition (source : Word) (gate : ℕ) (hGate : PublicSourceTable.bits source < gate) :
    gate = blockBase source (PublicSourceTable.outputIndex source gate) + localOffset source gate := by
  have hDiv := Nat.mod_add_div' (gate - (1 + PublicSourceTable.bits source)) (stride source)
  dsimp [blockBase, PublicSourceTable.outputIndex, localOffset] at *
  omega

theorem localOffset_lt (source : Word) (gate : ℕ) : localOffset source gate < stride source :=
  Nat.mod_lt _ (stride_positive source)

theorem blockBase_positive (source : Word) (output : ℕ) : 0 < blockBase source output := by
  unfold blockBase
  omega

theorem referenceAddress_lt (source : Word) (output row reference : ℕ) :
    referenceAddress source output row reference < blockBase source output + 3 * row := by
  unfold referenceAddress
  split_ifs with hInput hPrior
  · dsimp [blockBase]
    omega
  · have hSub : reference - PublicSourceTable.bits source < row := by omega
    omega
  · have hBase := blockBase_positive source output
    omega

/-- Every genuine reference field is earlier than the node that stores it. -/
theorem rowLeft_lt (source : Word) (side : Bool) (gate : ℕ)
    (hTag : rowTag source side gate = 2 ∨ rowTag source side gate = 3 ∨ rowTag source side gate = 4) :
    rowLeft source side gate < gate := by
  have hGate : PublicSourceTable.bits source < gate := by
    by_contra hNot
    have hLe : gate ≤ PublicSourceTable.bits source := by omega
    by_cases hZero : gate = 0
    · simp [rowTag, hZero] at hTag
    · simp [rowTag, hZero, hLe] at hTag
  have hZero : gate ≠ 0 := by omega
  have hDecomp := gate_decomposition source gate hGate
  have hLocal := localOffset_lt source gate
  have hMod := Nat.mod_add_div (localOffset source gate) 3
  unfold rowLeft
  rw [if_neg hZero, if_neg (not_le_of_gt hGate)]
  by_cases hOutput : localOffset source gate = 3 * source.length
  · rw [if_pos hOutput]
    by_cases hValid : ValidScalar (scalarContext source side gate)
    · rw [if_pos hValid]
      have hCount := count_scalarContext_le source side gate
      have hPositive : 0 < PublicSourceReaders.count (scalarContext source side gate) :=
        hValid.2.2.2.1
      rw [hOutput] at hDecomp
      omega
    · rw [if_neg hValid]
      omega
  · rw [if_neg hOutput]
    by_cases hActive : localOffset source gate / 3 <
        PublicSourceReaders.count (scalarContext source side gate)
    · rw [if_pos hActive]
      by_cases hThird : localOffset source gate % 3 = 2
      · rw [if_pos hThird]
        rw [hThird] at hMod
        omega
      · rw [if_neg hThird]
        have hPrior := referenceAddress_lt source (PublicSourceTable.outputIndex source gate)
          (localOffset source gate / 3)
          (if localOffset source gate % 3 = 0 then reference₀ (gateContext source side gate)
            else reference₁ (gateContext source side gate))
        omega
    · rw [if_neg hActive]
      omega

theorem rowRight_lt (source : Word) (side : Bool) (gate : ℕ)
    (hTag : rowTag source side gate = 3 ∨ rowTag source side gate = 4) :
    rowRight source side gate < gate := by
  rw [rowRight, if_pos hTag]
  split_ifs with hThird
  · have hDecomp := gate_decomposition source gate hThird.1
    have hMod := Nat.mod_add_div (localOffset source gate) 3
    rw [hThird.2.2] at hMod
    omega
  · exact rowLeft_lt source side gate (hTag.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))

theorem rowInput_lt (source : Word) (side : Bool) (gate : ℕ) (hTag : rowTag source side gate = 0) :
    rowLeft source side gate < PublicSourceTable.bits source := by
  have hZero : gate ≠ 0 := by intro h; simp [rowTag, h] at hTag
  have hInput : gate ≤ PublicSourceTable.bits source := by
    by_contra h
    simp only [rowTag, if_neg hZero, if_neg h] at hTag
    split_ifs at hTag <;> omega
  simp only [rowLeft, if_neg hZero, if_pos hInput]
  omega

theorem rowTag_cases (source : Word) (side : Bool) (gate : ℕ) :
    rowTag source side gate = 0 ∨ rowTag source side gate = 1 ∨ rowTag source side gate = 2 ∨
      rowTag source side gate = 3 ∨ rowTag source side gate = 4 := by
  unfold rowTag
  split_ifs <;> omega

theorem outputAddress_lt (source : Word) (i : Fin (PublicSourceTable.bits source)) :
    outputAddress source i.val < gateCount source := by
  have hMul : i.val * stride source + stride source ≤
      PublicSourceTable.bits source * stride source := by
    rw [← Nat.add_one_mul]
    exact Nat.mul_le_mul_right (stride source) (Nat.succ_le_of_lt i.isLt)
  unfold outputAddress blockBase gateCount
  have hStride : 3 * source.length < stride source := by unfold stride; omega
  omega

/-- Dependent finite gate obtained from the exact physical numeric fields. -/
def gate (source : Word) (side : Bool) (i : Fin (gateCount source)) :
    BoolGate (PublicSourceTable.bits source) (gateCount source) :=
  if h0 : rowTag source side i.val = 0 then
    .input ⟨rowLeft source side i.val, rowInput_lt source side i.val h0⟩
  else if h2 : rowTag source side i.val = 2 then
    .negate ⟨rowLeft source side i.val, (rowLeft_lt source side i.val (Or.inl h2)).trans i.isLt⟩
  else if h3 : rowTag source side i.val = 3 then
    .conj ⟨rowLeft source side i.val, (rowLeft_lt source side i.val (Or.inr (Or.inl h3))).trans i.isLt⟩
      ⟨rowRight source side i.val, (rowRight_lt source side i.val (Or.inl h3)).trans i.isLt⟩
  else if h4 : rowTag source side i.val = 4 then
    .disj ⟨rowLeft source side i.val, (rowLeft_lt source side i.val (Or.inr (Or.inr h4))).trans i.isLt⟩
      ⟨rowRight source side i.val, (rowRight_lt source side i.val (Or.inr h4)).trans i.isLt⟩
  else .constant false

def circuit (source : Word) (side : Bool) :
    BoolCircuit (PublicSourceTable.bits source) (PublicSourceTable.bits source) (gateCount source) where
  gate := gate source side
  output i := ⟨outputAddress source i.val, outputAddress_lt source i⟩

/-- Both normalized public circuits are well scoped on every word. -/
theorem circuit_wellScoped (source : Word) (side : Bool) : (circuit source side).WellScoped := by
  intro i
  change BoolGate.WellScoped i (gate source side i)
  unfold gate
  split_ifs with h0 h2 h3 h4
  · trivial
  · exact rowLeft_lt source side i.val (Or.inl h2)
  · exact ⟨rowLeft_lt source side i.val (Or.inr (Or.inl h3)), rowRight_lt source side i.val (Or.inl h3)⟩
  · exact ⟨rowLeft_lt source side i.val (Or.inr (Or.inr h4)), rowRight_lt source side i.val (Or.inr h4)⟩
  · trivial

def circuits (source : Word) : EOLCircuitPair (PublicSourceTable.bits source) (gateCount source) (gateCount source) where
  successor := circuit source true
  predecessor := circuit source false
  successorScoped := circuit_wellScoped source true
  predecessorScoped := circuit_wellScoped source false

/-- Header, zero source, output references and physical gate count are
literal values; no dependent-choice circuit is used by the FP writer. -/
theorem circuit_output_val (source : Word) (side : Bool) (i : Fin (PublicSourceTable.bits source)) :
    ((circuit source side).output i).val = outputAddress source i.val := rfl

end PublicSourceScoped
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
