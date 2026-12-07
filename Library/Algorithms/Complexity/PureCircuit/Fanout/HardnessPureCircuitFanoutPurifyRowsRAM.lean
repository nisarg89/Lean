import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPurifyPrepareRAM
import Mathlib.Tactic

/-!
# Physical append of every expanded PURIFY descriptor

The streamed predecessor bank feeds a complete counted append pass.
For each occurrence, one fixed command prepares and stores its exact
tagged PURIFY row in the larger closed bank.  The original raw rows
form the initial closed prefix and remain untouched by this append.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutPurifyRowsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open PureCircuitFanoutClosedStoreRAM
open PureCircuitFanoutPurifyPrepareRAM

def predecessorTagWords {n gates : ℕ} (C : PureCircuit n gates) : List ℕ :=
  List.ofFn (fun i : Fin C.fanoutSlotCount =>
    (C.closedWireCode C.slotCode
      (C.fanoutInputTag (C.slotCode.symm i))).val)

def emitFanoutPurifyRow : Com :=
  .seq prepareFanoutPurify storeClosedPreparedDescriptor

/-- One complete physical expanded PURIFY row. -/
theorem emitFanoutPurifyRow_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
    (i : Fin C.fanoutSlotCount)
    (hB : 3 < B)
    (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.raw.gates" = gates ∧
        σ.vars "fanout.slot.i" = i.val ∧
        σ.arrs "fanout.predecessor" = predecessorTagWords C ∧
        ClosedDescriptorPrefixes C.closedCircuit (gates + i.val) σ)
      emitFanoutPurifyRow
      (fun σ τ =>
        ClosedDescriptorPrefixes C.closedCircuit (gates + i.val + 1) τ ∧
        τ.vars "fanout.slot.i" = i.val ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.vars "fanout.raw.gates" = gates ∧
        τ.arrs "fanout.predecessor" = predecessorTagWords C ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      43 := by
  intro σ ⟨hnσ, hgσ, hiσ, hPredσ, hPrefixσ⟩
  let slot := C.slotCode.symm i
  let previous := (C.closedWireCode C.slotCode (C.fanoutInputTag slot)).val
  let j := C.closedGateCode C.slotCode (.inr (.inl slot))
  have hSlotCode : C.slotCode slot = i := C.slotCode.apply_symm_apply i
  have hj : j.val = gates + i.val := by
    rw [PureCircuit.closedGateCode_fanout_numeric, hSlotCode]
  obtain ⟨υ, rPrepare, hCursorυ, h0υ, h1υ, haυ, huυ, hvυ, hwυ,
    hArraysυ, hinυ, houtυ⟩ :=
    (prepareFanoutPurify_spec B n gates C.fanoutSlotCount i.val previous
      hB i.isLt (by simpa [PureCircuit.fanoutClosedWireCount] using hWire)
      (by simpa [PureCircuit.fanoutClosedGateCount] using hGate)
      ((C.closedWireCode C.slotCode (C.fanoutInputTag slot)).isLt.trans hWire))
      σ ⟨hnσ, hgσ, hiσ,
        by simp [hPredσ, predecessorTagWords],
        by simp [hPredσ, predecessorTagWords, previous, slot]⟩
  have hRegistersυ : DescriptorRegisters (C.closedCircuit.gate j) υ := by
    apply prepareFanoutPurify_registers C slot υ h0υ h1υ haυ huυ
    · simpa [hSlotCode] using hvυ
    · simpa [hSlotCode] using hwυ
  have hPrefixυ : ClosedDescriptorPrefixes C.closedCircuit j.val υ := by
    simpa [ClosedDescriptorPrefixes, hArraysυ, hj] using hPrefixσ
  obtain ⟨τ, rStore, hPrefixτ, _, hinτ, houtτ⟩ :=
    (storeClosedPreparedDescriptor_spec C.closedCircuit j hB hWire hGate)
      υ ⟨by simpa [hj] using hCursorυ, hRegistersυ, hPrefixυ⟩
  have rAll : Run B emitFanoutPurifyRow σ τ 43 := by
    simpa [emitFanoutPurifyRow] using rPrepare.seq rStore
  refine ⟨τ, rAll, by simpa [hj] using hPrefixτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rAll.frame_var "fanout.slot.i" (by decide)]; exact hiσ
  · rw [rAll.frame_var "fanout.raw.wires" (by decide)]; exact hnσ
  · rw [rAll.frame_var "fanout.raw.gates" (by decide)]; exact hgσ
  · rw [rAll.frame_arr "fanout.predecessor" (by decide)]; exact hPredσ
  · exact hinτ.trans hinυ
  · exact houtτ.trans houtυ

def emitFanoutPurifyAndAdvance : Com :=
  .seq emitFanoutPurifyRow
    (.assign "fanout.slot.i" (.add (.var "fanout.slot.i") (.lit 1)))

def emitAllFanoutPurifyRows : Com :=
  .seq (.assign "fanout.slot.i" (.lit 0))
    (.while (.lt (.var "fanout.slot.i") (.var "fanout.slot.count"))
      emitFanoutPurifyAndAdvance)

/-- All expanded PURIFY rows are produced in their exact dense gate
order. Their total physical cost is linear in the raw input-port count. -/
theorem emitAllFanoutPurifyRows_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
    (hB : 3 < B)
    (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.raw.gates" = gates ∧
        σ.vars "fanout.slot.count" = C.fanoutSlotCount ∧
        σ.arrs "fanout.predecessor" = predecessorTagWords C ∧
        ClosedDescriptorPrefixes C.closedCircuit gates σ)
      emitAllFanoutPurifyRows
      (fun σ τ =>
        ClosedDescriptorPrefixes C.closedCircuit (gates + C.fanoutSlotCount) τ ∧
        τ.vars "fanout.slot.i" = C.fanoutSlotCount ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.vars "fanout.raw.gates" = gates ∧
        τ.vars "fanout.slot.count" = C.fanoutSlotCount ∧
        τ.arrs "fanout.predecessor" = predecessorTagWords C ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (51 * C.fanoutSlotCount + 6) := by
  intro σ ⟨hnσ, hgσ, htσ, hPredσ, hPrefixσ⟩
  let t := C.fanoutSlotCount
  let I : Env → Prop := fun ρ =>
    ρ.vars "fanout.slot.i" ≤ t ∧
    ρ.vars "fanout.slot.count" = t ∧
    ρ.vars "fanout.raw.wires" = n ∧
    ρ.vars "fanout.raw.gates" = gates ∧
    ρ.arrs "fanout.predecessor" = predecessorTagWords C ∧
    ClosedDescriptorPrefixes C.closedCircuit (gates + ρ.vars "fanout.slot.i") ρ
  have htB : t < B := by
    dsimp [t, PureCircuit.fanoutClosedGateCount] at *
    omega
  have hstep : Spec B (fun ρ => I ρ ∧ ρ.vars "fanout.slot.i" < t)
      emitFanoutPurifyAndAdvance
      (fun ρ θ => I θ ∧ θ.vars "fanout.slot.i" = ρ.vars "fanout.slot.i" + 1)
      47 := by
    intro ρ ⟨⟨hle, hCount, hn, hg, hPred, hPrefix⟩, hlt⟩
    let i : Fin C.fanoutSlotCount := ⟨ρ.vars "fanout.slot.i", hlt⟩
    obtain ⟨υ, rRow, hPrefixυ, hiυ, hnυ, hgυ, hPredυ, _, _⟩ :=
      (emitFanoutPurifyRow_spec C i hB hWire hGate)
        ρ ⟨hn, hg, rfl, hPred, hPrefix⟩
    have eNext : (Expr.add (.var "fanout.slot.i") (.lit 1)).evalB B υ =
        some (i.val + 1) := by
      exact evalB_bin (op := .add)
        (evalB_var_iff.mpr ⟨hiυ.symm, by rw [hiυ]; omega⟩)
        (evalB_lit (by omega : 1 < B)) (by change i.val + 1 < B; omega)
    let θ := υ.setVar "fanout.slot.i" (i.val + 1)
    have rAdvance : Run B
        (.assign "fanout.slot.i" (.add (.var "fanout.slot.i") (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using Run.assign eNext
    have rAll : Run B emitFanoutPurifyAndAdvance ρ θ 47 := by
      simpa [emitFanoutPurifyAndAdvance] using rRow.seq rAdvance
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rAll.frame_var "fanout.slot.count" (by decide)]; exact hCount
      · simpa [θ] using hnυ
      · simpa [θ] using hgυ
      · simpa [θ] using hPredυ
      · simpa [θ, Nat.add_assoc, ClosedDescriptorPrefixes] using hPrefixυ
    exact ⟨θ, rAll, hIθ, by simp [θ, i]⟩
  have hloop := Spec.forRangeZero "fanout.slot.i" "fanout.slot.count"
    I t 47 htB (fun _ h => h.1) (fun _ h => h.2.1) hstep
  have hIzero : I (σ.setVar "fanout.slot.i" 0) := by
    refine ⟨by simp, by simpa using htσ, by simpa using hnσ,
      by simpa using hgσ, by simpa using hPredσ, ?_⟩
    simpa [ClosedDescriptorPrefixes] using hPrefixσ
  obtain ⟨τ, rAll, ⟨_, htτ, hnτ, hgτ, hPredτ, hPrefixτ⟩, hiτ⟩ :=
    hloop σ hIzero
  exact ⟨τ, by simpa [emitAllFanoutPurifyRows] using rAll,
    by simpa [hiτ] using hPrefixτ, hiτ, hnτ, hgτ, htτ, hPredτ,
    rAll.frame_inp (by decide), rAll.out_eq (by decide)⟩

end PureCircuitFanoutPurifyRowsRAM
end FairDivision.FE.Hardness
