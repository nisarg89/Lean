import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterInputWireNumeric
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# One physical initial sorter wire-map cell

The fixed arithmetic program computes the numeric label-copy output
wire and stores it into the current coordinate's `sorter.wireMap`
array.  The source circuit enters only through the correctness proof
of the numeric formula.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterInputCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterInputWireNumeric
open MarketTagArrayPrefix

/-- Fixed arithmetic and one store, reused for every copy. -/
def emitSorterInputCell : Com :=
  .seq
    (.assign "sorter.copyGateOffset"
      (.mul (.var "sorter.correctedGates")
        (.var "sorter.copy")))
    (.seq
      (.assign "sorter.copyGateAddress"
        (.add (.var "sorter.copyGateOffset")
          (.var "sorter.correctedOutputGate")))
      (.seq
        (.assign "sorter.nineGate"
          (.mul (.lit 9)
            (.var "sorter.copyGateAddress")))
        (.seq
          (.assign "sorter.inputWire"
            (.add
              (.add (.var "sorter.labelBase")
                (.var "sorter.nineGate"))
              (.lit 5)))
          (.store "sorter.wireMap"
            (.var "sorter.copy")
            (.var "sorter.inputWire")))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String)
    (v : ℕ) (hv : v < B)
    (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

/-- One cell extends the exact used prefix of the current wire map. -/
theorem emitSorterInputCell_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (coordinate : Fin N)
    (copy : Fin (q + 1))
    (hB : 9 < B)
    (hK : q + 1 < B)
    (hValueB :
      sorterInputWireAddress N M gates q
        coordinate.val copy.val < B) :
    let target := sorterInputWireWords C q coordinate
    Spec B
      (fun σ =>
        σ.vars "sorter.copy" = copy.val ∧
        σ.vars "sorter.correctedGates" =
          N * unaryDecoderGates M + gates + N * 4 ∧
        σ.vars "sorter.correctedOutputGate" =
          correctedOutputAddress N M gates
            coordinate.val ∧
        σ.vars "sorter.labelBase" =
          labelBoolWireBase N M q ∧
        PrefixFilled target
          (σ.arrs "sorter.wireMap") copy.val)
      emitSorterInputCell
      (fun σ τ =>
        PrefixFilled target
          (τ.arrs "sorter.wireMap")
          (copy.val + 1) ∧
        τ.vars "sorter.copy" = copy.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      21 := by
  dsimp
  intro σ ⟨hCopyσ, hGatesσ,
    hOutputσ, hBaseσ,
    hPrefixσ⟩
  let corrected :=
    N * unaryDecoderGates M + gates + N * 4
  let output := correctedOutputAddress
    N M gates coordinate.val
  let base := labelBoolWireBase N M q
  let offset := corrected * copy.val
  let address := offset + output
  let nine := 9 * address
  let value := sorterInputWireAddress
    N M gates q coordinate.val copy.val
  have hOffsetB : offset < B := by
    dsimp [value,
      sorterInputWireAddress,
      offset, corrected] at hValueB ⊢
    omega
  have hAddressB : address < B := by
    dsimp [value,
      sorterInputWireAddress,
      address, offset,
      corrected, output] at hValueB ⊢
    omega
  have hNineB : nine < B := by
    dsimp [value,
      sorterInputWireAddress,
      nine, address, offset,
      corrected, output] at hValueB ⊢
    omega
  have hBaseB : base < B := by
    dsimp [value, sorterInputWireAddress, base] at hValueB ⊢
    omega
  have hCorrectedB : corrected < B := by
    have hSquare : 1 ≤ (M + 1) * (M + 1) :=
      Nat.mul_le_mul (by omega : 1 ≤ M + 1) (by omega : 1 ≤ M + 1)
    have hDecoder : 4 ≤ unaryDecoderGates M := by
      unfold unaryDecoderGates unaryDecoderThresholdGates unaryDecoderExactGates
      omega
    have hRows := Nat.mul_le_mul_left N hDecoder
    dsimp [value,
      sorterInputWireAddress, correctedOutputAddress,
      corrected] at hValueB ⊢
    omega
  have hOutputB : output < B := by
    dsimp [value,
      sorterInputWireAddress,
      output] at hValueB ⊢
    omega
  have eOffset :
      (Expr.mul (.var "sorter.correctedGates")
        (.var "sorter.copy")).evalB B σ =
          some offset := by
    simpa [offset, corrected,
      Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalVar σ "sorter.correctedGates"
          corrected hCorrectedB hGatesσ)
        (evalVar σ "sorter.copy"
          copy.val (copy.isLt.trans hK)
          hCopyσ)
        hOffsetB)
  let σ0 := σ.setVar
    "sorter.copyGateOffset" offset
  have r0 : Run B
      (.assign "sorter.copyGateOffset"
        (.mul (.var "sorter.correctedGates")
          (.var "sorter.copy"))) σ σ0 4 := by
    simpa [σ0, Expr.size] using
      Run.assign eOffset
  have eAddress :
      (Expr.add (.var "sorter.copyGateOffset")
        (.var "sorter.correctedOutputGate")).evalB B σ0 = some address := by
    simpa [address, Bop.apply_add]
      using (evalB_bin (op := .add)
        (evalVar σ0 "sorter.copyGateOffset"
          offset hOffsetB rfl)
        (evalVar σ0
          "sorter.correctedOutputGate"
          output hOutputB
          (by simpa [σ0] using hOutputσ))
        hAddressB)
  let σ1 := σ0.setVar
    "sorter.copyGateAddress" address
  have r1 : Run B
      (.assign "sorter.copyGateAddress"
        (.add (.var "sorter.copyGateOffset")
          (.var "sorter.correctedOutputGate")))
      σ0 σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign eAddress
  have eNine :
      (Expr.mul (.lit 9)
        (.var "sorter.copyGateAddress")).evalB B σ1 = some nine := by
    simpa [nine, Bop.apply_mul]
      using (evalB_bin (op := .mul)
        (evalB_lit (by omega : 9 < B))
        (evalVar σ1
          "sorter.copyGateAddress"
          address hAddressB rfl)
        hNineB)
  let σ2 := σ1.setVar "sorter.nineGate" nine
  have r2 : Run B
      (.assign "sorter.nineGate"
        (.mul (.lit 9)
          (.var "sorter.copyGateAddress")))
      σ1 σ2 4 := by
    simpa [σ2, Expr.size] using
      Run.assign eNine
  have hPartialB : base + nine < B := by
    dsimp [value,
      sorterInputWireAddress,
      base, nine, address,
      offset, corrected, output] at hValueB ⊢
    omega
  have ePartial :
      (Expr.add (.var "sorter.labelBase")
        (.var "sorter.nineGate")).evalB B σ2 = some (base + nine) := by
    simpa [Bop.apply_add] using
      (evalB_bin (op := .add)
        (evalVar σ2 "sorter.labelBase"
          base hBaseB
          (by simpa [σ2, σ1, σ0]
            using hBaseσ))
        (evalVar σ2 "sorter.nineGate"
          nine hNineB rfl)
        hPartialB)
  have eValue :
      (Expr.add
        (.add (.var "sorter.labelBase")
          (.var "sorter.nineGate"))
        (.lit 5)).evalB B σ2 =
          some value := by
    have hv : base + nine + 5 = value := by
      simp [value, sorterInputWireAddress,
        base, nine, address,
        offset, corrected, output]
    rw [← hv]
    simpa [Bop.apply_add] using
      (evalB_bin (op := .add) ePartial
        (evalB_lit (by omega : 5 < B))
        (by change base + nine + 5 < B; rw [hv]; exact hValueB))
  let σ3 := σ2.setVar "sorter.inputWire"
    value
  have r3 : Run B
      (.assign "sorter.inputWire"
        (.add
          (.add (.var "sorter.labelBase")
            (.var "sorter.nineGate"))
          (.lit 5))) σ2 σ3 6 := by
    simpa [σ3, Expr.size] using
      Run.assign eValue
  have eCopy : (Expr.var "sorter.copy").evalB B σ3 = some copy.val := by
    exact evalVar σ3 "sorter.copy" copy.val
      (copy.isLt.trans hK)
      (by simpa [σ3, σ2, σ1, σ0]
        using hCopyσ)
  have eInput : (Expr.var "sorter.inputWire").evalB B σ3 = some value :=
    evalVar σ3 "sorter.inputWire"
      value hValueB rfl
  have hcapacity : copy.val <
      (σ3.arrs "sorter.wireMap").length := by
    rw [show σ3.arrs "sorter.wireMap" =
      σ.arrs "sorter.wireMap" by
        simp [σ3, σ2, σ1, σ0],
      hPrefixσ.1,
      sorterInputWireWords_length]
    exact copy.isLt
  let τ := σ3.setArr "sorter.wireMap"
    copy.val value
  have rStore : Run B
      (.store "sorter.wireMap"
        (.var "sorter.copy")
        (.var "sorter.inputWire"))
      σ3 τ 3 := by
    simpa [τ, Expr.size] using
      Run.store eCopy eInput hcapacity
  have hList : copy.val < (sorterInputWireWords C q coordinate).length := by
    simpa [sorterInputWireWords_length] using copy.isLt
  have hCell :
      (sorterInputWireWords C q
        coordinate)[copy.val]'hList = value := by
    exact sorterInputWireWords_at
      C q coordinate copy
  have hPrefixτ : PrefixFilled
      (sorterInputWireWords C q coordinate)
      (τ.arrs "sorter.wireMap")
      (copy.val + 1) := by
    have hstep := PrefixFilled.step
      (sorterInputWireWords C q coordinate)
      (σ.arrs "sorter.wireMap") copy.val hPrefixσ hList
    rw [hCell] at hstep
    simpa [τ, σ3, σ2, σ1, σ0, Env.setArr] using hstep
  have rAll := r0.seq (r1.seq
    (r2.seq (r3.seq rStore)))
  exact ⟨τ,
    by simpa [emitSorterInputCell] using rAll,
    hPrefixτ,
    by simpa [τ, σ3, σ2, σ1,
      σ0] using hCopyσ,
    rAll.frame_inp (by decide),
    rAll.out_eq (by decide)⟩

end StrongSpernerSorterInputCellRAM
end FairDivision.FE.Hardness
