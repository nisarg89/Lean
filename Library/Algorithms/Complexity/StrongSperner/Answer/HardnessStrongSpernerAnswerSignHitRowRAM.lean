import Mathlib.Data.List.GetD
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerLabelMeaning
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# Computing and storing one physical first-sign hit

The fixed row program calculates the original label-output address,
reads its code and the already constructed purity bit, tests the
requested sign, and writes one hit bit. No semantic hit table is
supplied to the machine.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerSignHitRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerGoodTableRAM
open StrongSpernerAnswerLabelMeaning
open StrongSpernerSorterInputWireNumeric
open MarketTagArrayPrefix

/-- The source numeric setup already produces these count registers. -/
def SignReadReady {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (coordinate : Fin N) (sign : Bool) (σ : Env) : Prop :=
  σ.vars "block.baseWires" = labelBoolWireBase N M (paperPurifyGates N M) ∧
  σ.vars "sorter.correctedGates" = C.correctedUnaryGates ∧
  σ.vars "sorter.rawGateBase" = N * unaryDecoderGates M + gates ∧
  σ.vars "sign.coordinate" = coordinate.val ∧
  σ.vars "sign.sign" = bitWord sign ∧
  σ.vars "sign.count" = paperCopyCount N M ∧
  σ.arrs "answer.assignment" = assignmentWords value ∧
  σ.arrs "answer.goodCopies" = goodCopyWords C hN hM value

def markSignHit : Com :=
  .ite (.eq (.var "sign.good") (.lit 1))
    (.ite (.eq (.var "sign.labelCode") (.var "sign.sign"))
      (.assign "sign.hit" (.lit 1)) (.assign "sign.hit" (.lit 0)))
    (.assign "sign.hit" (.lit 0))

def produceSignHitRow : Com :=
  .seq
    (.assign "sign.outputGate"
      (.add (.add (.var "sorter.rawGateBase")
        (.mul (.lit 4) (.var "sign.coordinate"))) (.lit 3)))
    (.seq
      (.assign "sign.labelAddress"
        (.add (.add (.var "block.baseWires")
          (.mul (.lit 9)
            (.add (.mul (.var "sorter.correctedGates") (.var "sign.cursor"))
              (.var "sign.outputGate")))) (.lit 5)))
      (.seq
        (.assign "sign.labelCode"
          (.get "answer.assignment" (.var "sign.labelAddress")))
        (.seq
          (.assign "sign.good" (.get "answer.goodCopies" (.var "sign.cursor")))
          (.seq markSignHit
            (.store "sign.hits" (.var "sign.cursor") (.var "sign.hit"))))))

/-- One complete physical hit row extends the exact computed prefix.
The arithmetic margins are the already proved scalar/circuit sizes. -/
theorem produceSignHitRow_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (coordinate : Fin N) (sign : Bool) (copy : Fin (paperCopyCount N M))
    (hB : 13 < B) (hCopies : paperCopyCount N M < B)
    (hCorrected : C.correctedUnaryGates < B)
    (hWires : C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5 < B) :
    Spec B
      (fun σ => SignReadReady C hN hM value coordinate sign σ ∧
        σ.vars "sign.cursor" = copy.val ∧
        PrefixFilled (rawSignHitWords C hN hM value coordinate sign)
          (σ.arrs "sign.hits") copy.val)
      produceSignHitRow
      (fun σ τ => PrefixFilled (rawSignHitWords C hN hM value coordinate sign)
          (τ.arrs "sign.hits") (copy.val + 1) ∧
        τ.vars "sign.cursor" = copy.val ∧
        SignReadReady C hN hM value coordinate sign τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      44 := by
  intro σ ⟨hReady, hCursor, hPrefix⟩
  rcases hReady with ⟨hBase, hCorrectedσ, hRawBase, hCoord, hSign, hCount,
    hAssignment, hGoodArray⟩
  let q := paperPurifyGates N M
  let rawBase := N * unaryDecoderGates M + gates
  let gate := correctedOutputAddress N M gates coordinate.val
  let address := sorterInputWireAddress N M gates q coordinate.val copy.val
  let code := labelCode C hN hM value coordinate copy
  let good := if copy ∈ C.paperSelectionGoodFin hN hM
    (C.restrictedPaperRawValueFin hN hM value) then 1 else 0
  let hit := if good = 1 ∧ code = bitWord sign then 1 else 0
  have hGate : gate < C.correctedUnaryGates := by
    dsimp [gate, correctedOutputAddress, StrongSpernerCircuit.correctedUnaryGates,
      StrongSpernerCircuit.unaryRawGates]
    have hi := coordinate.isLt
    omega
  let D := strongSpernerPaperCircuitFin C hN hM
  let closedLabel := D.closedWireCode D.slotCode (D.oldTag (labelWire C hN hM coordinate copy))
  have hAddress : closedLabel.val = address := by
    rw [D.closedWireCode_old_numeric, labelWire_numeric]
  have hAddressB : address < B := by
    have hi := (labelWire C hN hM coordinate copy).isLt
    rw [labelWire_numeric] at hi
    exact hi.trans hWires
  have hAddressIndex : address < (assignmentWords value).length := by
    rw [← hAddress, assignmentWords_length]
    exact closedLabel.isLt
  have hLabelGet : (σ.arrs "answer.assignment")[address]? = some code := by
    rw [hAssignment, List.getElem?_eq_getElem hAddressIndex]
    have hh := assignmentWords_at_label C hN hM value coordinate copy
    rw [List.getD_eq_getElem _ _ hAddressIndex] at hh
    exact congrArg some hh
  have hGoodIndex : copy.val < (goodCopyWords C hN hM value).length := by simp
  have hGoodGet : (σ.arrs "answer.goodCopies")[copy.val]? = some good := by
    rw [hGoodArray, List.getElem?_eq_getElem hGoodIndex]
    simp [goodCopyWords, good]
  have hTargetIndex : copy.val < (rawSignHitWords C hN hM value coordinate sign).length := by
    simp
  have hStoreIndex : copy.val < (σ.arrs "sign.hits").length := by
    rw [hPrefix.1]
    exact hTargetIndex
  have hTarget : (rawSignHitWords C hN hM value coordinate sign)[copy.val] = hit := by
    simp [rawSignHitWords, hit, good, code]
  have hPrefixNext := PrefixFilled.step _ _ _ hPrefix hTargetIndex
  rw [hTarget] at hPrefixNext
  have hCoordB : coordinate.val < B := by
    have h : N * 4 ≤ C.correctedUnaryGates := by
      dsimp [StrongSpernerCircuit.correctedUnaryGates]; omega
    have hi := coordinate.isLt
    omega
  have hFour : 4 * coordinate.val < B := by
    have hi := coordinate.isLt
    have hc : N * 4 ≤ C.correctedUnaryGates := by
      dsimp [StrongSpernerCircuit.correctedUnaryGates]; omega
    omega
  have hRawBaseB : rawBase < B := by
    have hc : rawBase ≤ C.correctedUnaryGates := by
      dsimp [rawBase, StrongSpernerCircuit.correctedUnaryGates,
        StrongSpernerCircuit.unaryRawGates]; omega
    omega
  have hGateB : gate < B := hGate.trans hCorrected
  have hIntermediate : rawBase + 4 * coordinate.val < B := by
    dsimp [gate, correctedOutputAddress] at hGateB
    dsimp [rawBase]
    omega
  have hCopyB : copy.val < B := copy.isLt.trans hCopies
  have hCodeB : code < B := by
    have hh := valueCode_le_two (value closedLabel)
    change valueCode (value closedLabel) < B
    omega
  have hGoodB : good < B := by dsimp [good]; split_ifs <;> omega
  have hSignB : bitWord sign < B := by cases sign <;> simp [bitWord] <;> omega
  have hPartial : labelBoolWireBase N M q < B ∧
      C.correctedUnaryGates * copy.val < B ∧
      C.correctedUnaryGates * copy.val + gate < B ∧
      9 * (C.correctedUnaryGates * copy.val + gate) < B ∧
      labelBoolWireBase N M q + 9 * (C.correctedUnaryGates * copy.val + gate) < B := by
    have hh : address = labelBoolWireBase N M q +
        9 * (C.correctedUnaryGates * copy.val + gate) + 5 := by
      simp [address, sorterInputWireAddress, gate,
        StrongSpernerCircuit.correctedUnaryGates, StrongSpernerCircuit.unaryRawGates]
    rw [hh] at hAddressB
    omega
  dsimp [produceSignHitRow, markSignHit]
  run_vcg
  all_goals simp_all [gate, correctedOutputAddress, address, sorterInputWireAddress,
    rawBase, hit, good, q, SignReadReady, StrongSpernerCircuit.correctedUnaryGates,
    StrongSpernerCircuit.unaryRawGates, Nat.mul_comm, Nat.add_assoc]

end StrongSpernerAnswerSignHitRowRAM
end FairDivision.FE.Hardness
