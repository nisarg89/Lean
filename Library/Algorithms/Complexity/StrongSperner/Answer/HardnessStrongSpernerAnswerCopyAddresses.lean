import Mathlib.Data.List.GetD
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableAnswer
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyCopyWireNumeric
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyCopyCompanionPrivacy
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutNumericTags
import Mathlib.Tactic

/-!
# Direct numeric source-answer reads for the numbered unary copies

The companion repair is needed in the mathematical proof but changes
none of the numbered copy leaves. The executable answer machine can
therefore read the original closed assignment at a simple arithmetic
address, without physically constructing a repaired assignment or
searching for companion tags.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerCopyAddresses

open StrongSpernerPurifyCopyWireNumeric

/-- One natural-word code per three-valued assignment cell. -/
def valueCode : PureValue → ℕ
  | .zero => 0
  | .one => 1
  | .garbage => 2

@[simp] theorem valueCode_le_two (v : PureValue) : valueCode v ≤ 2 := by
  cases v <;> decide

@[simp] theorem valueCode_lt_two_iff (v : PureValue) :
    valueCode v < 2 ↔ v.IsPure := by
  cases v <;> simp [valueCode, PureValue.IsPure]

@[simp] theorem valueCode_eq_one_iff (v : PureValue) :
    valueCode v = 1 ↔ v = .one := by
  cases v <;> simp [valueCode]

def assignmentWords {n : ℕ} (value : Fin n → PureValue) : List ℕ :=
  List.ofFn (fun u => valueCode (value u))

@[simp] theorem assignmentWords_length {n : ℕ} (value : Fin n → PureValue) :
    (assignmentWords value).length = n := by simp [assignmentWords]

theorem assignmentWords_at {n : ℕ} (value : Fin n → PureValue) (u : Fin n) :
    (assignmentWords value).getD u.val 0 = valueCode (value u) := by
  have hu : u.val < (assignmentWords value).length := by
    simpa only [assignmentWords_length] using u.isLt
  rw [List.getD_eq_getElem _ _ hu]
  simp [assignmentWords]

/-- The original raw sorter wire carrying the selected chain leaf. -/
def copyWire {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (copy : Fin (paperCopyCount N M))
    (input : Fin N × Fin M) :
    Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5) :=
  parallelSorterOldWire
    (boolBlockWireCode
      ((12 + (N * M) * 2) + (N * M) * (paperPurifyGates N M * 2))
      ((paperPurifyGates N M + 1) * C.correctedUnaryGates)
      (.inl (freePurifyCopyWire input ((paperCopyEquiv N M hN hM).symm copy))))

/-- The copy leaf cannot be one of the companion cells repaired in
the Selection Lemma, including a different input's companion. -/
theorem copyWire_ne_companion
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (copy : Fin (paperCopyCount N M))
    (input companion : Fin N × Fin M) :
    copyWire C hN hM copy input ≠ C.feedbackCompanion companion := by
  intro heq
  have hOld := (parallelSorterWireCode
    (C.labelStageWires (paperPurifyGates N M)) N
    (paperPurifyGates N M + 1)).injective heq
  have hBool := (boolBlockWireCode
    ((12 + (N * M) * 2) + (N * M) * (paperPurifyGates N M * 2))
    ((paperPurifyGates N M + 1) * C.correctedUnaryGates)).injective
      (Sum.inl.inj hOld)
  exact freePurifyCopyWire_ne_companion input companion
    ((paperCopyEquiv N M hN hM).symm copy) (Sum.inl.inj hBool)

/-- The paper's computable repaired reader equals an untouched raw
assignment cell at every numbered copy coordinate. -/
theorem paperSelectionCopiesFin_eq_raw
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5) → PureValue)
    (copy : Fin (paperCopyCount N M)) (i : Fin N) (j : Fin M) :
    C.paperSelectionCopiesFin hN hM value copy i j =
      value (copyWire C hN hM copy (i, j)) := by
  unfold StrongSpernerCircuit.paperSelectionCopiesFin
  rw [← freePurifyCopyWire_value]
  change C.repairedSorterValueFin value (copyWire C hN hM copy (i, j)) = _
  rw [C.repairedSorterValueFin_eq]
  exact replaceWireValues_away value C.feedbackCompanion
    (fun t => repairedCompanion (value (C.feedbackRoot t))) _
    (fun t => (copyWire_ne_companion C hN hM copy (i, j) t).symm)

/-- Finite embeddings of old wires preserve the numeric leaf address. -/
theorem copyWire_numeric
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (copy : Fin (paperCopyCount N M))
    (input : Fin N × Fin M) :
    (copyWire C hN hM copy input).val =
      freePurifyCopyWireAddress N M (paperPurifyGates N M)
        (finProdFinEquiv input).val copy.val := by
  change (freePurifyCopyWire input ((paperCopyEquiv N M hN hM).symm copy)).val = _
  exact freePurifyCopyWire_numeric input ((paperCopyEquiv N M hN hM).symm copy)

/-- In the final one-consumer circuit the old-wire tag also preserves
this numeric address. Thus no fanout occurrence table is needed by
answer extraction. -/
theorem closed_copy_numeric
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (copy : Fin (paperCopyCount N M))
    (input : Fin N × Fin M) :
    let D := strongSpernerPaperCircuitFin C hN hM
    (D.closedWireCode D.slotCode (D.oldTag (copyWire C hN hM copy input))).val =
      freePurifyCopyWireAddress N M (paperPurifyGates N M)
        (finProdFinEquiv input).val copy.val := by
  dsimp only
  rw [PureCircuit.closedWireCode_old_numeric]
  exact copyWire_numeric C hN hM copy input

/-- A single physical read of the closed assignment gives precisely
one semantic leaf code used by the paper's good-copy filter. -/
theorem assignmentWords_at_copy
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M)) (i : Fin N) (j : Fin M) :
    (assignmentWords value).getD
      (freePurifyCopyWireAddress N M (paperPurifyGates N M)
        (finProdFinEquiv (i, j)).val copy.val) 0 =
      valueCode (C.paperSelectionCopiesFin hN hM
        (C.restrictedPaperRawValueFin hN hM value) copy i j) := by
  rw [paperSelectionCopiesFin_eq_raw]
  unfold StrongSpernerCircuit.restrictedPaperRawValueFin
  rw [← closed_copy_numeric C hN hM copy (i, j)]
  exact assignmentWords_at _ _

end StrongSpernerAnswerCopyAddresses
end FairDivision.FE.Hardness
