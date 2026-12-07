import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolResultSlotRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# One physical previous-result wire address

After the kind-dependent result slot has been selected, two fixed
instructions add the block base and store the wire address in the
previous-result array. This array is read by later Boolean macro
blocks.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockResultAddressRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerBoolBlockNumericAddresses
open MarketTagArrayPrefix

def previousWireWords
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ) : List ℕ :=
  List.ofFn fun i : Fin gates =>
    baseWires + 9 * i.val +
      resultSlot (boolKind (C.circuit.gate i))

theorem previousWireWords_length
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ) :
    (previousWireWords C baseWires).length = gates := by
  simp [previousWireWords]

theorem previousWireWords_eq_typed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ) :
    previousWireWords C baseWires =
      List.ofFn (fun i : Fin gates =>
        (boolBlockGateWire (baseWires := baseWires)
          C.circuit i).val) := by
  apply List.ext_getElem
  · simp [previousWireWords]
  · intro i hi hj
    simp [previousWireWords,
      boolBlockGateWire_numeric]

def storeResultAddress : Com :=
  .seq
    (.assign "block.resultAddress"
      (.add (.var "block.base")
        (.var "block.resultSlot")))
    (.store "block.previousWire"
      (.var "raw.gate.i")
      (.var "block.resultAddress"))

theorem storeResultAddress_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (baseWires : ℕ) (i : Fin gates)
    (hGB : gates < B)
    (haddressB :
      baseWires + 9 * i.val +
        resultSlot
          (boolKind (C.circuit.gate i)) < B) :
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = i.val ∧
        σ.vars "block.base" =
          baseWires + 9 * i.val ∧
        σ.vars "block.resultSlot" =
          resultSlot (boolKind (C.circuit.gate i)) ∧
        PrefixFilled (previousWireWords C baseWires)
          (σ.arrs "block.previousWire") i.val)
      storeResultAddress
      (fun σ τ =>
        PrefixFilled (previousWireWords C baseWires)
          (τ.arrs "block.previousWire")
            (i.val + 1) ∧
        τ.vars "raw.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      7 := by
  intro σ ⟨hindex, hbase, hslot, hprefix⟩
  let v := baseWires + 9 * i.val +
    resultSlot (boolKind (C.circuit.gate i))
  have hbaseB : baseWires + 9 * i.val < B := by
    omega
  have hslotB :
      resultSlot (boolKind (C.circuit.gate i)) < B := by
    omega
  have ebase : (Expr.var "block.base").evalB B σ =
      some (baseWires + 9 * i.val) := by
    simpa [hbase] using
      (evalB_var (B := B) (σ := σ)
        (x := "block.base")
        (by simpa [hbase] using hbaseB))
  have eslot :
      (Expr.var "block.resultSlot").evalB B σ =
        some (resultSlot
          (boolKind (C.circuit.gate i))) := by
    simpa [hslot] using
      (evalB_var (B := B) (σ := σ)
        (x := "block.resultSlot")
        (by simpa [hslot] using hslotB))
  have eadd :
      (Expr.add (.var "block.base")
        (.var "block.resultSlot")).evalB B σ =
          some v := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ebase eslot
        (by simpa only [hbase, hslot,
            Bop.apply_add, v] using haddressB))
  let υ := σ.setVar "block.resultAddress" v
  have rAddress : Run B
      (.assign "block.resultAddress"
        (.add (.var "block.base")
          (.var "block.resultSlot")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign eadd
  have hindexυ : υ.vars "raw.gate.i" = i.val := by
    simpa [υ] using hindex
  have eindex : (Expr.var "raw.gate.i").evalB B υ =
      some i.val := by
    have hiB : i.val < B := i.isLt.trans hGB
    simpa [hindexυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "raw.gate.i")
        (by simpa [hindexυ] using hiB))
  have evalue :
      (Expr.var "block.resultAddress").evalB B υ =
        some v := by
    simpa [υ] using
      (evalB_var (B := B) (σ := υ)
        (x := "block.resultAddress")
        (by simpa [υ] using haddressB))
  have hcapacity : i.val <
      (υ.arrs "block.previousWire").length := by
    rw [show υ.arrs "block.previousWire" =
        σ.arrs "block.previousWire" by simp [υ],
      hprefix.1, previousWireWords_length]
    exact i.isLt
  let τ := υ.setArr "block.previousWire" i.val v
  have rStore : Run B
      (.store "block.previousWire"
        (.var "raw.gate.i")
        (.var "block.resultAddress"))
      υ τ 3 := by
    simpa [τ, Expr.size] using
      Run.store eindex evalue hcapacity
  have hiList : i.val < (previousWireWords C baseWires).length := by
    simpa [previousWireWords_length] using i.isLt
  have hcell :
      (previousWireWords C baseWires)[i.val]'hiList = v := by
    simp only [previousWireWords, List.getElem_ofFn, v]
  have hprefixτ :
      PrefixFilled (previousWireWords C baseWires)
        (τ.arrs "block.previousWire")
          (i.val + 1) := by
    have hstep := PrefixFilled.step
      (previousWireWords C baseWires)
      (σ.arrs "block.previousWire") i.val hprefix hiList
    rw [hcell] at hstep
    simpa [τ, υ, Env.setArr] using hstep
  exact ⟨τ,
    by simpa [storeResultAddress] using
      rAddress.seq rStore,
    hprefixτ,
    by simpa [τ] using hindexυ,
    rStore.frame_inp (by decide) |>.trans
      (rAddress.frame_inp (by decide)),
    (rStore.out_eq (by decide)).trans
      (rAddress.out_eq (by decide))⟩

end StrongSpernerBoolBlockResultAddressRAM
end FairDivision.FE.Hardness
