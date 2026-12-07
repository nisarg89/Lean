import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputPortRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# One physical copied unary input-map cell

After the flattened input index, PURIFY row base, and selected copy
port are in registers, this command computes the exact old-wire
address and stores it in `block.inputWire`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerPurifyCopyWireNumeric
open StrongSpernerParallelNumericGateArrays
open MarketTagArrayPrefix

def purifyInputWireWords (N M q : ℕ) : List ℕ :=
  List.ofFn (fun address : Fin ((q + 1) * (N * M)) =>
    let pair : Fin (q + 1) × Fin (N * M) :=
      finProdFinEquiv.symm address
    (freePurifyCopyWire
      (finProdFinEquiv.symm pair.2) pair.1).val)

theorem purifyInputWireWords_length
    (N M q : ℕ) :
    (purifyInputWireWords N M q).length =
      (q + 1) * (N * M) := by
  simp [purifyInputWireWords]


def finishPurifyInputCell : Com :=
  .seq
    (.assign "copy.input.address"
      (.add (.var "copy.input.rowBase")
        (.var "copy.port")))
    (.store "block.inputWire"
      (.var "raw.gate.i")
      (.var "copy.input.address"))

theorem finishPurifyInputCell_spec
    {N M q B : ℕ}
    (hq : 0 < q)
    (copy : Fin (q + 1))
    (unary : Fin (N * M))
    (hB : 0 < B)
    (hlenB : (q + 1) * (N * M) < B)
    (hrowB :
      (12 + (N * M) * 2) +
        (q * 2) * unary.val < B)
    (hportB :
      (if copy.val < q then 2 * copy.val
       else 2 * (q - 1) + 1) < B)
    (haddressB :
      (12 + (N * M) * 2) +
        (q * 2) * unary.val +
        (if copy.val < q then 2 * copy.val
         else 2 * (q - 1) + 1) < B) :
    let address := finProdFinEquiv (copy, unary)
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = address.val ∧
        σ.vars "copy.input.rowBase" =
          (12 + (N * M) * 2) +
            (q * 2) * unary.val ∧
        σ.vars "copy.port" =
          (if copy.val < q then 2 * copy.val
           else 2 * (q - 1) + 1) ∧
        PrefixFilled (purifyInputWireWords N M q)
          (σ.arrs "block.inputWire") address.val)
      finishPurifyInputCell
      (fun σ τ =>
        PrefixFilled (purifyInputWireWords N M q)
          (τ.arrs "block.inputWire")
            (address.val + 1) ∧
        τ.vars "raw.gate.i" = address.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      7 := by
  dsimp
  intro σ ⟨hindex, hrow, hport, hprefix⟩
  let address := finProdFinEquiv (copy, unary)
  have hi : address.val < (purifyInputWireWords N M q).length := by
    rw [purifyInputWireWords_length]
    exact address.isLt
  let row := (12 + (N * M) * 2) +
    (q * 2) * unary.val
  let port := if copy.val < q then
    2 * copy.val else 2 * (q - 1) + 1
  let value := row + port
  have erow :
      (Expr.var "copy.input.rowBase").evalB B σ =
        some row := by
    simpa [row, hrow] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.input.rowBase")
        (by simpa [row, hrow] using hrowB))
  have eport :
      (Expr.var "copy.port").evalB B σ =
        some port := by
    simpa [port, hport] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.port")
        (by simpa [port, hport] using hportB))
  have eadd :
      (Expr.add (.var "copy.input.rowBase")
        (.var "copy.port")).evalB B σ =
          some value := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) erow eport
        (by simpa only [row, port,
            value, hrow, hport,
            Bop.apply_add] using haddressB))
  let υ := σ.setVar "copy.input.address" value
  have hrAddress : Run B
      (.assign "copy.input.address"
        (.add (.var "copy.input.rowBase")
          (.var "copy.port"))) σ υ 4 := by
    simpa [υ, Expr.size] using
      Run.assign eadd
  have hcell :
      (purifyInputWireWords N M q)[address.val]'hi =
        value := by
    have hlookup :
        (purifyInputWireWords N M q)[address.val]'hi =
          (freePurifyCopyWire
            (finProdFinEquiv.symm unary) copy).val := by
      simp only [purifyInputWireWords,List.getElem_ofFn,Fin.eta,address,Equiv.symm_apply_apply]
    rw [hlookup,
      freePurifyCopyWire_numeric
        (finProdFinEquiv.symm unary) copy]
    simp only [freePurifyCopyWireAddress,Equiv.apply_symm_apply,if_neg (Nat.ne_of_gt hq),row,port,value]
    split <;> rfl
  have hindexυ : υ.vars "raw.gate.i" =
      address.val := by simpa [υ,address] using hindex
  have hvalueυ : υ.vars "copy.input.address" =
      value := by simp [υ]
  have hprefixυ :
      PrefixFilled (purifyInputWireWords N M q)
        (υ.arrs "block.inputWire")
          address.val := by
    simpa [υ,address] using hprefix
  obtain ⟨τ, hrStore, hprefixτ,
    hindexτ, hinτ, houtτ⟩ :=
    storeColumn_run B address.val value
      "block.inputWire" "copy.input.address"
      (purifyInputWireWords N M q) υ
      (by simpa [purifyInputWireWords_length]
        using hlenB)
      (by simpa [purifyInputWireWords_length]
        using address.isLt)
      haddressB hcell hindexυ hvalueυ
      hprefixυ
  exact ⟨τ,
    by simpa [finishPurifyInputCell]
      using hrAddress.seq hrStore,
    hprefixτ, hindexτ,
    hinτ.trans (hrAddress.frame_inp
      (by decide)),
    houtτ.trans (hrAddress.out_eq
      (by decide))⟩

end StrongSpernerPurifyInputCellRAM
end FairDivision.FE.Hardness
