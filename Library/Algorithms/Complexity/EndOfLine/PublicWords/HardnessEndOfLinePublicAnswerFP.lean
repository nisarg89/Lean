import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicSourceFP
import Algorithms.Complexity.EndOfLine.Mesh.HardnessEndOfLinePolynomialMesh
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerFirstPointFields

/-!
# Actual FP public EOL answer map

The input is the ordinary Complexitylib pair of the original public EOL
word and a target StrongSperner answer word. The map skips the height field
of its first point and rounds its next N coordinate fields. Capped reading
keeps malformed binary fields polynomial while exact successful-parser
observations cover every accepted noncanonical padded field. Invalid public
source promises use the canonical upstream empty-witness convention.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.PublicAnswerFP

open Complexity Complexity.Tactic.PolyTime
open FairDivision.FE.Hardness
open PublicNaturalFieldFP
open GameTheory.Complexity.Backend

abbrev Word := List Bool

def sourceWord (z : Word) : Word := pairFst z
def targetWord (z : Word) : Word := pairSnd z

def nodeBits (input : Word) : ℕ := PublicSourceTable.bits input
def gridSide (input : Word) : ℕ := PolynomialMesh.sideLength (nodeBits input)
def bits (z : Word) : ℕ := nodeBits (sourceWord z)
def mesh (z : Word) : ℕ := gridSide (sourceWord z)

/-- A bit rule receives `(originalPair,unaryOutputIndex)`. Advancing by
index+1 skips the first point's height coordinate, then its preceding body
coordinates. No later point in the accepted answer is traversed. -/
def currentField (u : Word) : Word :=
  PublicNaturalFieldFP.advance (fun u => targetWord (pairFst u))
    (fun u => (pairSnd u).length + 1) u

def gridValue (u : Word) : ℕ :=
  PublicNaturalFieldFP.readCapped (fun u => mesh (pairFst u)) currentField u

def roundBit (z : Word) (i : ℕ) : Bool :=
  decide (mesh z - 1 < 2 * gridValue (pair z (List.replicate i true)))

def roundFlag (u : Word) : Word := [roundBit (pairFst u) (pairSnd u).length]

def rawAnswer (z : Word) : Word := (List.range (bits z)).map (roundBit z)

local instance (input : Word) : Decidable (endOfLineSourceValid input) :=
  decidable_of_iff (endOfLineSourceFlag input = [true]) (endOfLineSourceFlag_accept input)

def answerBits (z : Word) : Word :=
  if GameTheory.Complexity.Backend.endOfLineSourceValid (sourceWord z) then rawAnswer z else []

@[polytime] theorem sourceWord_mem_FP : sourceWord ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem targetWord_mem_FP : targetWord ∈ FP := Cobham.sndBlock_mem_FP
@[polytime] theorem nodeBits_unary : UnaryFn nodeBits := PublicSourceTable.bits_unary
@[polytime] theorem gridSide_unary : UnaryFn gridSide := by
  unfold gridSide PolynomialMesh.sideLength FieldParameters.dimension
  polytime
@[polytime] theorem bits_unary : UnaryFn bits := nodeBits_unary.comp sourceWord_mem_FP
@[polytime] theorem mesh_unary : UnaryFn mesh := gridSide_unary.comp sourceWord_mem_FP

@[polytime] theorem currentField_mem_FP : currentField ∈ FP :=
  PublicNaturalFieldFP.advance_mem_FP
    (mem_FP_comp Cobham.fstBlock_mem_FP targetWord_mem_FP)
    (UnaryFn.index.add (UnaryFn.const 1))

@[polytime] theorem gridValue_unary : UnaryFn gridValue :=
  PublicNaturalFieldFP.readCapped_unary mesh_unary.lift currentField_mem_FP

/-- The bit rule reads only the source/answer context and the unary index
length, so reconstructing that explicit context preserves its observation. -/
theorem gridValue_reframe (u : Word) :
    gridValue (pair (pairFst u) (List.replicate (pairSnd u).length true)) = gridValue u := by
  simp [gridValue, PublicNaturalFieldFP.readCapped, currentField,
    PublicNaturalFieldFP.advance_eq]

@[polytime] theorem roundFlag_mem_FP : roundFlag ∈ FP := by
  have hTest : FPPred (fun u : Word => mesh (pairFst u) - 1 < 2 * gridValue u) :=
    FPPred.lt (mesh_unary.lift.sub (UnaryFn.const 1)) ((UnaryFn.const 2).mul gridValue_unary)
  have hFlag := hTest.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])
  apply mem_FP_of_eq hFlag
  intro u
  by_cases h : mesh (pairFst u) - 1 < 2 * gridValue u
  · simp [roundFlag, roundBit, gridValue_reframe, h]
  · simp [roundFlag, roundBit, gridValue_reframe, h]

/-- The complete literal N-bit output writer has a certified actual machine,
using the existing bounded binary conversion and field-skip machines. -/
@[polytime] theorem rawAnswer_mem_FP : rawAnswer ∈ FP := by
  exact bitwise_mem_FP bits_unary.mem_FP roundFlag_mem_FP (by
    intro z i
    simp [roundFlag])

/-- One actual all-word FP public answer function. -/
theorem answer_mem_FP : answerBits ∈ FP := by
  have hSource := PublicSourceFP.sourceValid_pred.comp sourceWord_mem_FP
  exact hSource.ite_mem_FP rawAnswer_mem_FP (constFn_mem_FP [])

/-- Literal empty answer on the existing upstream invalid-source branch. -/
theorem answer_on_invalid (input answer : Word)
    (h : ¬ GameTheory.Complexity.Backend.endOfLineSourceValid input) :
    answerBits (pair input answer) = [] := by simp [answerBits, sourceWord, h]

/-- The cap is inactive for any successfully decoded bounded coordinate,
regardless of noncanonical trailing zero bits in its physical body. -/
theorem gridValue_on_point (input answer : Word)
    (points : Fin ((3 * nodeBits input + 1) + (3 * nodeBits input + 1)) →
      Fin (3 * nodeBits input + 1) → Fin (gridSide input))
    (hDecode : decodeStrongSpernerTwoSignAnswerWord (3 * nodeBits input + 1)
      (gridSide input) answer = some points) (i : Fin (nodeBits input)) :
    gridValue (pair (pair input answer) (List.replicate i.val true)) =
      (points ⟨0, by omega⟩ ⟨1 + i.val, by omega⟩).val := by
  let coordinate : Fin (3 * nodeBits input + 1) := ⟨1 + i.val, by omega⟩
  have hField := StrongSpernerFirstPointFields.answer_coordinate
    (3 * nodeBits input + 1) (gridSide input) (by omega) answer points hDecode coordinate
  have hRead : Computability.decodeNat (PublicNaturalFieldFP.body
      (currentField (pair (pair input answer) (List.replicate i.val true)))) =
        (points ⟨0, by omega⟩ coordinate).val := by
    simpa [currentField, PublicNaturalFieldFP.advance_eq, targetWord, coordinate, Nat.add_comm] using hField
  unfold gridValue PublicNaturalFieldFP.readCapped
  rw [PublicNaturalFieldFP.naturalBody_value, hRead]
  simpa [mesh, sourceWord, coordinate] using
    min_eq_left (points ⟨0, by omega⟩ coordinate).isLt.le

/-- Exact equivalence between the actual natural threshold and the
manuscript's rational half-threshold, with the zero-based grid denominator. -/
theorem rational_round_iff (M value : ℕ) (hM : 2 ≤ M) :
    ((1 : ℚ) / 2 < (value : ℚ) / ((M - 1 : ℕ) : ℚ)) ↔ M - 1 < 2 * value := by
  have hDen : (0 : ℚ) < ((M - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < M - 1 by omega)
  rw [lt_div_iff₀ hDen]
  have hNat : (((M - 1 : ℕ) : ℚ) < 2 * (value : ℚ)) ↔ M - 1 < 2 * value := by
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    exact hNat.mp (by linarith)
  · intro h
    have h' := hNat.mpr h
    linarith

set_option maxRecDepth 4096 in
/-- Exact raw N-bit answer for the first point of every successfully parsed
StrongSperner answer word, with no serialization-canonicality premise. -/
theorem rawAnswer_on_points (input answer : Word)
    (points : Fin ((3 * nodeBits input + 1) + (3 * nodeBits input + 1)) →
      Fin (3 * nodeBits input + 1) → Fin (gridSide input))
    (hDecode : decodeStrongSpernerTwoSignAnswerWord (3 * nodeBits input + 1)
      (gridSide input) answer = some points) :
    rawAnswer (pair input answer) = eolWordToList
      (RoutedEndpoints.decodeNode (EndpointCaps.body
        (StrongSpernerDisplacement.gridPoint (points ⟨0, by omega⟩)))) := by
  apply List.ext_getElem
  · simp [rawAnswer, bits, sourceWord, eolWordToList]
  · intro j hj hk
    have hj' : j < nodeBits input := by simpa [rawAnswer, bits, sourceWord] using hj
    let i : Fin (nodeBits input) := ⟨j, hj'⟩
    have hIndex : SegmentField.coordinateIndex (some ((0 : Fin 3), i)) =
        (⟨1 + j, by omega⟩ : Fin (3 * nodeBits input + 1)) := by
      apply Fin.ext
      simp [SegmentField.coordinateIndex, i, finProdFinEquiv, Nat.add_comm]
    have hValue : gridValue (pair (pair input answer) (List.replicate j true)) =
        (points ⟨0, by omega⟩ ⟨1 + j, by omega⟩).val :=
      gridValue_on_point input answer points hDecode i
    have hThreshold := rational_round_iff (gridSide input)
      (points ⟨0, by omega⟩ ⟨1 + j, by omega⟩).val
      (PolynomialMesh.sideLength_two_le (nodeBits input))
    have hLeft : (rawAnswer (pair input answer))[j]'hj =
        roundBit (pair input answer) j := by
      simp only [rawAnswer, List.getElem_map, List.getElem_range]
    let decoded := RoutedEndpoints.decodeNode (EndpointCaps.body
      (StrongSpernerDisplacement.gridPoint (points ⟨0, by omega⟩)))
    have hRight : (eolWordToList decoded)[j]'hk =
        decide ((1 : ℚ) / 2 <
          ((points ⟨0, by omega⟩ (SegmentField.coordinateIndex (some ((0 : Fin 3), i)))).val : ℚ) /
            ((gridSide input - 1 : ℕ) : ℚ)) := by
      have hjList : j < (List.ofFn decoded).length := hk
      exact List.getElem_ofFn hjList
    change (rawAnswer (pair input answer))[j]'hj = (eolWordToList decoded)[j]'hk
    rw [hLeft, hRight, hIndex]
    simp only [roundBit, mesh, sourceWord, pairFst_pair, hValue]
    exact decide_eq_decide.mpr hThreshold.symm

/-- The public answer agrees with the existing semantic decoder whenever
that decoder succeeds; it does not need to inspect the remaining points. -/
theorem rawAnswer_on_decode (input answer : Word) (v : Fin (nodeBits input) → Bool)
    (hDecode : FieldProgram.decodeCircuitAnswer (nodeBits input) (gridSide input) answer = some v) :
    rawAnswer (pair input answer) = eolWordToList v := by
  cases hPoints : decodeStrongSpernerTwoSignAnswerWord (3 * nodeBits input + 1)
      (gridSide input) answer with
  | none =>
      simp [FieldProgram.decodeCircuitAnswer, StrongSpernerDisplacement.firstAnswerPoint, hPoints] at hDecode
  | some points =>
      have hVertex : RoutedEndpoints.decodeNode (EndpointCaps.body
          (StrongSpernerDisplacement.gridPoint (points ⟨0, by omega⟩))) = v := by
        simpa [FieldProgram.decodeCircuitAnswer, StrongSpernerDisplacement.firstAnswerPoint, hPoints] using hDecode
      rw [← hVertex]
      exact rawAnswer_on_points input answer points hPoints

/-- Canonical valid-source agreement with the existing exact semantic
first-point/rounding routine, for arbitrary accepted physical encodings. -/
theorem answer_on_decode (input answer : Word) (v : Fin (nodeBits input) → Bool)
    (hSource : GameTheory.Complexity.Backend.endOfLineSourceValid input)
    (hDecode : FieldProgram.decodeCircuitAnswer (nodeBits input) (gridSide input) answer = some v) :
    answerBits (pair input answer) = eolWordToList v := by
  rw [answerBits, if_pos (by simpa [sourceWord] using hSource)]
  exact rawAnswer_on_decode input answer v hDecode

/-- Every accepted target word yields the exact upstream public EOL
relation. Exclusive degree one and designated-source exclusion come from
the strengthened literal field endpoint theorem. -/
theorem every_answer_sound (input answer : Word)
    (hSource : GameTheory.Complexity.Backend.endOfLineSourceValid input)
    (hAnswer : ((FieldProgram.fieldCircuit (PublicSourceScoped.circuits input)
      (PublicSourceFP.sourceZero input) (gridSide input)).promisedLabel
        (PolynomialMesh.sideLength_two_le (nodeBits input))).IsTwoSignAnswerWord answer) :
    GameTheory.Complexity.Backend.endOfLineRelation input (answerBits (pair input answer)) := by
  let E := (PublicSourceFP.promisedInstance input hSource).toFiniteEOLInstance
  obtain ⟨v, hDecode, hEndpoint⟩ := PolynomialMesh.every_circuit_answer_endpoint
    (PublicSourceScoped.circuits input) E rfl rfl answer hAnswer
  rw [answer_on_decode input answer v hSource hDecode]
  exact PublicSourceFP.endpoint_relation input hSource v hEndpoint.1 hEndpoint.2

/-- Invalid public sources have the exact accepted upstream empty witness,
regardless of the target answer or its syntax. -/
theorem invalid_answer_sound (input answer : Word)
    (hSource : ¬ GameTheory.Complexity.Backend.endOfLineSourceValid input) :
    GameTheory.Complexity.Backend.endOfLineRelation input (answerBits (pair input answer)) := by
  rw [answer_on_invalid input answer hSource]
  exact PublicSourceFP.invalid_source_relation input hSource

/-- One total all-answer relation theorem, using the canonical public
source promise and the actual generated field circuit on its valid branch. -/
theorem public_answer_sound (input answer : Word)
    (hAnswer : GameTheory.Complexity.Backend.endOfLineSourceValid input →
      ((FieldProgram.fieldCircuit (PublicSourceScoped.circuits input)
        (PublicSourceFP.sourceZero input) (gridSide input)).promisedLabel
          (PolynomialMesh.sideLength_two_le (nodeBits input))).IsTwoSignAnswerWord answer) :
    GameTheory.Complexity.Backend.endOfLineRelation input (answerBits (pair input answer)) := by
  by_cases hSource : GameTheory.Complexity.Backend.endOfLineSourceValid input
  · exact every_answer_sound input answer hSource (hAnswer hSource)
  · exact invalid_answer_sound input answer hSource

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.PublicAnswerFP
