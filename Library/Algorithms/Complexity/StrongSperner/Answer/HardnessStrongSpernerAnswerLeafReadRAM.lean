import Mathlib.Data.List.GetD
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerCopyAddresses
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerRootMapWordBounds
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputPortRAM
import Mathlib.Tactic

/-!
# Physical reading of one numbered unary answer leaf

The fixed command computes the chain port and numeric wire address,
then reads its three-valued code from the closed assignment. Neither a
wire map nor a repaired value table is supplied as input.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerLeafReadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerAnswerCopyAddresses
open StrongSpernerPurifyCopyWireNumeric
open StrongSpernerRootMapWordBounds

/-- The last numbered copy uses the high port of the final PURIFY
gate. The other copies use the corresponding low port. -/
def readCopyLeaf : Com :=
  .seq
    (.ite (.lt (.var "answer.copy") (.var "copy.q"))
      (.assign "answer.port" (.mul (.lit 2) (.var "answer.copy")))
      (.assign "answer.port" (.var "copy.lastPort")))
    (.seq
      (.assign "answer.address"
        (.add (.add (.var "copy.rootBase")
          (.mul (.var "copy.pairWidth") (.var "answer.unary")))
          (.var "answer.port")))
      (.assign "answer.value"
        (.get "answer.assignment" (.var "answer.address"))))

/-- The physical read agrees with the exact numbered leaves of the
paper selection proof. The precomputed three scalar dimensions are
produced by the existing fixed copied-input-map setup command. -/
theorem readCopyLeaf_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (copy : Fin (paperCopyCount N M)) (input : Fin N × Fin M)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    let q := paperPurifyGates N M
    Spec B
      (fun σ => σ.vars "answer.copy" = copy.val ∧
        σ.vars "answer.unary" = (finProdFinEquiv input).val ∧
        σ.vars "copy.q" = q ∧
        σ.vars "copy.rootBase" = 12 + 2 * (N * M) ∧
        σ.vars "copy.pairWidth" = 2 * q ∧
        σ.vars "copy.lastPort" = 2 * (q - 1) + 1 ∧
        σ.arrs "answer.assignment" = assignmentWords value)
      readCopyLeaf
      (fun σ τ => τ.vars "answer.value" =
        valueCode (C.paperSelectionCopiesFin hN hM
          (C.restrictedPaperRawValueFin hN hM value) copy input.1 input.2) ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      30 := by
  dsimp only
  intro σ ⟨hCopy, hInput, hQ, hRoot, hWidth, hLast, hArray⟩
  let q := paperPurifyGates N M
  have hNM : 2 ≤ N * M := by nlinarith
  have hK : 12 ≤ paperCopyCount N M := by
    dsimp [paperCopyCount]
    nlinarith
  have hqK : q + 1 = paperCopyCount N M :=
    paperPurifyGates_add_one N M hN hM
  have hq : 0 < q := by omega
  let leaf := copyWire C hN hM copy input
  let D := strongSpernerPaperCircuitFin C hN hM
  let closedLeaf := D.closedWireCode D.slotCode (D.oldTag leaf)
  let code := valueCode (value closedLeaf)
  let port := if copy.val < q then 2 * copy.val else 2 * (q - 1) + 1
  let row := (12 + 2 * (N * M)) + (2 * q) * (finProdFinEquiv input).val
  let address := row + port
  have hFree :
      freePurifyCopyWireAddress N M q (finProdFinEquiv input).val copy.val = address := by
    by_cases hlt : copy.val < q
    · simp [address, row, port, freePurifyCopyWireAddress, hq.ne', hlt] <;> ring
    · simp [address, row, port, freePurifyCopyWireAddress, hq.ne', hlt] <;> ring
  have hAddress : closedLeaf.val = address :=
    (closed_copy_numeric C hN hM copy input).trans hFree
  have hIndex : address < (assignmentWords value).length := by
    rw [← hAddress, assignmentWords_length]
    exact closedLeaf.isLt
  have hGet : (σ.arrs "answer.assignment")[address]?.getD 0 = code := by
    rw [← List.getD_eq_getElem?_getD, hArray, ← hAddress]
    exact assignmentWords_at value closedLeaf
  have hBounds := rootBankWordBounds_of_budget N M q B hBudget
  have hMapBounds := inputMapWordBounds_of_budget N M q B hN (by omega) hq hBudget
  let chainCopy : Fin (q + 1) := (paperCopyEquiv N M hN hM).symm copy
  have hCopyVal : chainCopy.val = copy.val := rfl
  have hCell := hMapBounds.cells chainCopy (finProdFinEquiv input)
  have hUnaryB : (finProdFinEquiv input).val < B :=
    (finProdFinEquiv input).isLt.trans hMapBounds.nm
  have hCopyB : copy.val < B := by
    have hc := chainCopy.isLt
    rw [hCopyVal] at hc
    exact hc.trans hMapBounds.copies
  have hCodeB : code < B := by
    have hc := valueCode_le_two (value closedLeaf)
    have hb := hBounds.wordTwelve
    omega
  have hRowB : row < B := by
    have hc := hCell.2.2.2.1
    simpa [row, Nat.mul_comm] using hc
  have hPortB : port < B := by
    have hc := hCell.2.2.2.2.2.2.1
    simpa [port, hCopyVal] using hc
  have hAddressB : address < B := by
    have hc := hCell.2.2.2.2.2.2.2
    simpa [address, row, port, hCopyVal, Nat.mul_comm, Nat.add_assoc] using hc
  have hValue : code = valueCode (C.paperSelectionCopiesFin hN hM
      (C.restrictedPaperRawValueFin hN hM value) copy input.1 input.2) := by
    have hh := assignmentWords_at_copy C hN hM value copy input.1 input.2
    rw [← closed_copy_numeric C hN hM copy input] at hh
    rw [assignmentWords_at] at hh
    exact hh
  have hDoubleCopy : 2 * copy.val < B := by
    have hh := hCell.2.2.2.2.1
    simpa [hCopyVal] using hh
  have hProduct : (2 * q) * (finProdFinEquiv input).val < B := by
    have hh := hCell.2.2.1
    simpa [Nat.mul_comm] using hh
  have hRootB := hBounds.rootStart
  have hWidthB := hBounds.twiceQ
  have hLastB := hMapBounds.lastPort
  have hQB := hBounds.qBound
  have hThree : 3 < B := by have hh := hBounds.wordTwelve; omega
  dsimp [readCopyLeaf]
  run_vcg
  all_goals simp_all [q, port, row, address, Nat.mul_comm, Nat.add_assoc]
  all_goals
    have hNot : ¬ copy.val < paperPurifyGates N M := by omega
    simp_all [q, if_neg hNot, Nat.mul_comm, Nat.add_assoc]

end StrongSpernerAnswerLeafReadRAM
end FairDivision.FE.Hardness
