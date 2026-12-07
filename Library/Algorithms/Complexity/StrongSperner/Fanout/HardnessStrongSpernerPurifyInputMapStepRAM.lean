import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapOffsetRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputPortRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputCellRAM
import Mathlib.Tactic

/-!
# One complete physical copied unary input-map step

A fixed command computes the flattened input index, the PURIFY row
base, the chosen low or final high port, then stores the exact wire
address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputMapStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPurifyInputMapOffsetRAM
open StrongSpernerPurifyInputPortRAM
open StrongSpernerPurifyInputCellRAM
open MarketTagArrayPrefix

def producePurifyInputMapCell : Com :=
  .seq preparePurifyInputMapOffsets
    (.seq selectPurifyCopyPort
      finishPurifyInputCell)

theorem producePurifyInputMapCell_spec
    {N M q B : ℕ}
    (hq : 0 < q)
    (copy : Fin (q + 1))
    (unary : Fin (N * M))
    (hB : 9 < B)
    (hcountB : N * M < B)
    (hqB : q < B)
    (hcopyB : copy.val < B)
    (hwidthB : q * 2 < B)
    (hrootB : 12 + 2 * (N * M) < B)
    (hproductB : (N * M) * copy.val < B)
    (hflatB :
      unary.val + (N * M) * copy.val < B)
    (hrowProductB :
      (q * 2) * unary.val < B)
    (hrowB :
      (12 + 2 * (N * M)) +
        (q * 2) * unary.val < B)
    (hleafB : 2 * copy.val < B)
    (hlastB : 2 * (q - 1) + 1 < B)
    (hportB :
      (if copy.val < q then 2 * copy.val
       else 2 * (q - 1) + 1) < B)
    (haddressB :
      (12 + (N * M) * 2) +
        (q * 2) * unary.val +
        (if copy.val < q then 2 * copy.val
         else 2 * (q - 1) + 1) < B)
    (hwholeB : (q + 1) * (N * M) < B) :
    let address := finProdFinEquiv (copy, unary)
    Spec B
      (fun σ =>
        σ.vars "copy.input.count" = N * M ∧
        σ.vars "copy.index" = copy.val ∧
        σ.vars "copy.unary" = unary.val ∧
        σ.vars "copy.rootBase" =
          12 + 2 * (N * M) ∧
        σ.vars "copy.pairWidth" = q * 2 ∧
        σ.vars "copy.q" = q ∧
        σ.vars "copy.lastPort" =
          2 * (q - 1) + 1 ∧
        PrefixFilled (purifyInputWireWords N M q)
          (σ.arrs "block.inputWire") address.val)
      producePurifyInputMapCell
      (fun σ τ =>
        PrefixFilled (purifyInputWireWords N M q)
          (τ.arrs "block.inputWire")
            (address.val + 1) ∧
        τ.vars "copy.index" = copy.val ∧
        τ.vars "copy.unary" = unary.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      27 := by
  dsimp
  intro σ ⟨hcountσ, hcopyσ, hunaryσ,
    hrootσ, hwidthσ, hqσ,
    hlastσ, hprefixσ⟩
  let address : Fin ((q + 1) * (N * M)) :=
    finProdFinEquiv (copy, unary)
  obtain ⟨υ, hrOffsets, hindexυ,
    hrowυ, hcopyυ, hunaryυ,
    harrυ, hinυ, houtυ⟩ :=
    (preparePurifyInputMapOffsets_spec
      B (N * M) q unary.val copy.val
      (by omega) hcountB hqB
      (unary.isLt.trans hcountB) hcopyB
      hrootB hwidthB hproductB hflatB
      hrowProductB hrowB)
      σ ⟨hcountσ, hcopyσ, hunaryσ,
        hrootσ, hwidthσ⟩
  have hqυ : υ.vars "copy.q" = q := by
    rw [hrOffsets.frame_var "copy.q"
      (by decide)]
    exact hqσ
  have hlastυ : υ.vars "copy.lastPort" =
      2 * (q - 1) + 1 := by
    rw [hrOffsets.frame_var "copy.lastPort"
      (by decide)]
    exact hlastσ
  obtain ⟨θ, hrPort, hportθ,
    hcopyθ, harrθ, hinθ, houtθ⟩ :=
    (selectPurifyCopyPort_spec B q copy.val
      hq hqB hcopyB hleafB hlastB)
      υ ⟨hqυ, hcopyυ, hlastυ⟩
  have hindexθ : θ.vars "raw.gate.i" =
      address.val := by
    rw [hrPort.frame_var "raw.gate.i"
      (by decide), hindexυ]
    exact (StrongSpernerParallelNumericGateArrays.finProdFinEquiv_numeric copy unary).symm
  have hrowθ : θ.vars "copy.input.rowBase" =
      (12 + (N * M) * 2) +
        (q * 2) * unary.val := by
    rw [hrPort.frame_var "copy.input.rowBase"
      (by decide)]
    simpa [Nat.mul_comm] using hrowυ
  have hprefixθ :
      PrefixFilled (purifyInputWireWords N M q)
        (θ.arrs "block.inputWire")
          address.val := by
    rw [harrθ, harrυ]
    exact hprefixσ
  obtain ⟨τ, hrFinish, hprefixτ,
    _, hinτ, houtτ⟩ :=
    (finishPurifyInputCell_spec hq copy unary
      (by omega) hwholeB (by simpa only [Nat.mul_comm (N * M) 2] using hrowB) hportB
      haddressB) θ
      ⟨hindexθ, hrowθ, hportθ,
        hprefixθ⟩
  have hcopyτ : τ.vars "copy.index" =
      copy.val := by
    rw [hrFinish.frame_var "copy.index"
      (by decide)]
    exact hcopyθ
  have hunaryτ : τ.vars "copy.unary" =
      unary.val := by
    rw [hrFinish.frame_var "copy.unary"
      (by decide),
      hrPort.frame_var "copy.unary"
        (by decide)]
    exact hunaryυ
  exact ⟨τ,
    by simpa [producePurifyInputMapCell]
      using hrOffsets.seq
        (hrPort.seq hrFinish),
    hprefixτ, hcopyτ, hunaryτ,
    by rw [hinτ, hinθ, hinυ],
    by rw [houtτ, houtθ, houtυ]⟩

end StrongSpernerPurifyInputMapStepRAM
end FairDivision.FE.Hardness
