import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSinkPrepareRAM
import Mathlib.Tactic

/-!
# Complete physical sink-NOR accumulator pass

Each old wire's streamed fanout sink is consumed once by a NOR row.
The single physical accumulator begins at the closing-cycle output
and advances to each new NOR output, including the empty-wire case.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutSinkRowsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open PureCircuitFanoutClosedStoreRAM
open PureCircuitFanoutSinkPrepareRAM

def sinkTagWords {n gates : ℕ} (C : PureCircuit n gates) : List ℕ :=
  List.ofFn (fun u : Fin n =>
    (C.closedWireCode C.slotCode (C.fanoutSinkTag u)).val)

def sinkAccumulatorAt {n gates : ℕ}
    (C : PureCircuit n gates) (k : ℕ) : ℕ :=
  (C.closedWireCode C.slotCode
    (FanoutPath.terminal (C.cycleTag true) C.sinkNorTag
      (C.sinkOrder.take k))).val

def emitSinkNorRow : Com :=
  .seq prepareSinkNor
    (.seq storeClosedPreparedDescriptor
      (.assign "fanout.sink.accumulator" (.var "gate.w")))

/-- One physical sink row and accumulator update. -/
theorem emitSinkNorRow_spec
    {n gates B : ℕ} (C : PureCircuit n gates) (u : Fin n)
    (hB : 3 < B) (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => σ.vars "fanout.wire.i" = u.val ∧
        σ.vars "fanout.sink.wireBase" = n + 2 * C.fanoutSlotCount ∧
        σ.vars "fanout.sink.gateBase" = gates + C.fanoutSlotCount ∧
        σ.vars "fanout.sink.accumulator" = sinkAccumulatorAt C u.val ∧
        σ.arrs "fanout.current" = sinkTagWords C ∧
        ClosedDescriptorPrefixes C.closedCircuit
          (gates + C.fanoutSlotCount + u.val) σ)
      emitSinkNorRow
      (fun σ τ =>
        ClosedDescriptorPrefixes C.closedCircuit
          (gates + C.fanoutSlotCount + u.val + 1) τ ∧
        τ.vars "fanout.sink.accumulator" = sinkAccumulatorAt C (u.val + 1) ∧
        τ.vars "fanout.wire.i" = u.val ∧
        τ.vars "fanout.sink.wireBase" = n + 2 * C.fanoutSlotCount ∧
        τ.vars "fanout.sink.gateBase" = gates + C.fanoutSlotCount ∧
        τ.arrs "fanout.current" = sinkTagWords C ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      39 := by
  intro σ ⟨huσ, hWireBaseσ, hGateBaseσ, hAccσ, hSinksσ, hPrefixσ⟩
  let j := C.closedGateCode C.slotCode (.inr (.inr (.inl u)))
  let input := (C.closedWireCode C.slotCode (C.sinkNorInputTag u)).val
  let sink := (C.closedWireCode C.slotCode (C.fanoutSinkTag u)).val
  have hj : j.val = gates + C.fanoutSlotCount + u.val :=
    C.closedGateCode_sink_numeric u
  have hInput : sinkAccumulatorAt C u.val = input := by
    rw [sinkAccumulatorAt, ← sinkNorInputTag_prefix C u]
  have hWireAddress : n + 2 * C.fanoutSlotCount + u.val < B := by
    rw [← C.closedWireCode_sinkNor_numeric u]
    exact (C.closedWireCode C.slotCode (C.sinkNorTag u)).isLt.trans hWire
  obtain ⟨υ, rPrepare, hCursorυ, h0υ, h1υ, haυ, huυ, hvυ, hwυ,
    hArraysυ, hinυ, houtυ⟩ :=
    (prepareSinkNor_spec B u.val input sink
      (n + 2 * C.fanoutSlotCount) (gates + C.fanoutSlotCount)
      hB ((C.closedWireCode C.slotCode (C.sinkNorInputTag u)).isLt.trans hWire)
      ((C.closedWireCode C.slotCode (C.fanoutSinkTag u)).isLt.trans hWire)
      hWireAddress (by rw [← hj]; exact j.isLt.trans hGate))
      σ ⟨huσ, by simpa [hInput] using hAccσ, hWireBaseσ, hGateBaseσ,
        by simp [hSinksσ, sinkTagWords],
        by simp [hSinksσ, sinkTagWords, sink]⟩
  have hRegsυ : DescriptorRegisters (C.closedCircuit.gate j) υ :=
    prepareSinkNor_registers C u υ h0υ h1υ haυ huυ hvυ hwυ
  have hPrefixυ : ClosedDescriptorPrefixes C.closedCircuit j.val υ := by
    simpa [ClosedDescriptorPrefixes, hArraysυ, hj] using hPrefixσ
  obtain ⟨θ, rStore, hPrefixθ, _, hinθ, houtθ⟩ :=
    (storeClosedPreparedDescriptor_spec C.closedCircuit j hB hWire hGate)
      υ ⟨by simpa [hj] using hCursorυ, hRegsυ, hPrefixυ⟩
  have hwθ : θ.vars "gate.w" = n + 2 * C.fanoutSlotCount + u.val := by
    rw [rStore.frame_var "gate.w" (by decide)]
    exact hwυ
  let τ := θ.setVar "fanout.sink.accumulator"
    (n + 2 * C.fanoutSlotCount + u.val)
  have rAcc : Run B (.assign "fanout.sink.accumulator" (.var "gate.w")) θ τ 2 := by
    apply Run.assign
    simpa only [hwθ] using
      (evalB_var (B := B) (σ := θ) (x := "gate.w") (by rwa [hwθ]))
  have rAll : Run B emitSinkNorRow σ τ 39 := by
    simpa [emitSinkNorRow] using rPrepare.seq (rStore.seq rAcc)
  refine ⟨τ, rAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [τ, ClosedDescriptorPrefixes, hj] using hPrefixθ
  · simp [τ, sinkAccumulatorAt, sinkNorAccumulator_succ C u,
      C.closedWireCode_sinkNor_numeric]
  · rw [rAll.frame_var "fanout.wire.i" (by decide)]; exact huσ
  · rw [rAll.frame_var "fanout.sink.wireBase" (by decide)]; exact hWireBaseσ
  · rw [rAll.frame_var "fanout.sink.gateBase" (by decide)]; exact hGateBaseσ
  · rw [rAll.frame_arr "fanout.current" (by decide)]; exact hSinksσ
  · exact (rAcc.frame_inp (by decide)).trans (hinθ.trans hinυ)
  · exact (rAcc.out_eq (by decide)).trans (houtθ.trans houtυ)

def emitSinkNorAndAdvance : Com :=
  .seq emitSinkNorRow
    (.assign "fanout.wire.i" (.add (.var "fanout.wire.i") (.lit 1)))

def emitAllSinkNorRows : Com :=
  .seq (.assign "fanout.wire.i" (.lit 0))
    (.while (.lt (.var "fanout.wire.i") (.var "fanout.raw.wires"))
      emitSinkNorAndAdvance)

/-- The complete sink path is physically emitted, leaving its final
accumulator for the last closing NOT gate. -/
theorem emitAllSinkNorRows_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
    (hB : 3 < B) (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.sink.wireBase" = n + 2 * C.fanoutSlotCount ∧
        σ.vars "fanout.sink.gateBase" = gates + C.fanoutSlotCount ∧
        σ.vars "fanout.sink.accumulator" =
          2 * n + 2 * C.fanoutSlotCount + 1 ∧
        σ.arrs "fanout.current" = sinkTagWords C ∧
        ClosedDescriptorPrefixes C.closedCircuit (gates + C.fanoutSlotCount) σ)
      emitAllSinkNorRows
      (fun σ τ =>
        ClosedDescriptorPrefixes C.closedCircuit
          (gates + C.fanoutSlotCount + n) τ ∧
        τ.vars "fanout.sink.accumulator" =
          (C.closedWireCode C.slotCode C.closureRootTag).val ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (47 * n + 6) := by
  intro σ ⟨hnσ, hWireBaseσ, hGateBaseσ, hAccσ, hSinksσ, hPrefixσ⟩
  let I : Env → Prop := fun ρ =>
    ρ.vars "fanout.wire.i" ≤ n ∧
    ρ.vars "fanout.raw.wires" = n ∧
    ρ.vars "fanout.sink.wireBase" = n + 2 * C.fanoutSlotCount ∧
    ρ.vars "fanout.sink.gateBase" = gates + C.fanoutSlotCount ∧
    ρ.vars "fanout.sink.accumulator" = sinkAccumulatorAt C (ρ.vars "fanout.wire.i") ∧
    ρ.arrs "fanout.current" = sinkTagWords C ∧
    ClosedDescriptorPrefixes C.closedCircuit
      (gates + C.fanoutSlotCount + ρ.vars "fanout.wire.i") ρ
  have hnB : n < B := by dsimp [PureCircuit.fanoutClosedWireCount] at hWire; omega
  have hstep : Spec B (fun ρ => I ρ ∧ ρ.vars "fanout.wire.i" < n)
      emitSinkNorAndAdvance
      (fun ρ θ => I θ ∧ θ.vars "fanout.wire.i" = ρ.vars "fanout.wire.i" + 1)
      43 := by
    intro ρ ⟨⟨hle, hn, hWireBase, hGateBase, hAcc, hSinks, hPrefix⟩, hlt⟩
    let u : Fin n := ⟨ρ.vars "fanout.wire.i", hlt⟩
    obtain ⟨υ, rRow, hPrefixυ, hAccυ, huυ, hWireBaseυ, hGateBaseυ,
      hSinksυ, _, _⟩ :=
      (emitSinkNorRow_spec C u hB hWire hGate)
        ρ ⟨rfl, hWireBase, hGateBase, hAcc, hSinks, hPrefix⟩
    have eNext : (Expr.add (.var "fanout.wire.i") (.lit 1)).evalB B υ =
        some (u.val + 1) := by
      exact evalB_bin (op := .add)
        (evalB_var_iff.mpr ⟨huυ.symm, by rw [huυ]; omega⟩)
        (evalB_lit (by omega : 1 < B)) (by change u.val + 1 < B; omega)
    let θ := υ.setVar "fanout.wire.i" (u.val + 1)
    have rAdvance : Run B
        (.assign "fanout.wire.i" (.add (.var "fanout.wire.i") (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using Run.assign eNext
    have rAll : Run B emitSinkNorAndAdvance ρ θ 43 := by
      simpa [emitSinkNorAndAdvance] using rRow.seq rAdvance
    have hIθ : I θ := by
      refine ⟨by simp [θ], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rAll.frame_var "fanout.raw.wires" (by decide)]; exact hn
      · simpa [θ] using hWireBaseυ
      · simpa [θ] using hGateBaseυ
      · simpa [θ] using hAccυ
      · simpa [θ] using hSinksυ
      · simpa [θ, Nat.add_assoc, ClosedDescriptorPrefixes] using hPrefixυ
    exact ⟨θ, rAll, hIθ, by simp [θ, u]⟩
  have hloop := Spec.forRangeZero "fanout.wire.i" "fanout.raw.wires"
    I n 43 hnB (fun _ h => h.1) (fun _ h => h.2.1) hstep
  have hIzero : I (σ.setVar "fanout.wire.i" 0) := by
    refine ⟨by simp, by simpa using hnσ, by simpa using hWireBaseσ,
      by simpa using hGateBaseσ, ?_, by simpa using hSinksσ, ?_⟩
    · simpa [sinkAccumulatorAt, C.closedWireCode_cycle_numeric,
        FanoutPath.terminal] using hAccσ
    · simpa [ClosedDescriptorPrefixes] using hPrefixσ
  obtain ⟨τ, rAll, ⟨_, hnτ, _, _, hAccτ, _, hPrefixτ⟩, huτ⟩ :=
    hloop σ hIzero
  refine ⟨τ, by simpa [emitAllSinkNorRows] using rAll, ?_, ?_, hnτ,
    rAll.frame_inp (by decide), rAll.out_eq (by decide)⟩
  · simpa [huτ] using hPrefixτ
  · have hTake : C.sinkOrder.take n = C.sinkOrder :=
      List.take_of_length_le (by simp [PureCircuit.sinkOrder])
    simpa [huτ, sinkAccumulatorAt, hTake, PureCircuit.closureRootTag] using hAccτ

end PureCircuitFanoutSinkRowsRAM
end FairDivision.FE.Hardness
