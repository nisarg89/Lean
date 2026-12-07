import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutRawPrepareRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSlotPrefixAddresses
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutClosedStoreRAM
import Mathlib.Tactic

/-!
# Complete physical rewired raw descriptor prefix

The original raw six-column bank is loaded in address order.  Its
input fields are replaced using the physically enumerated slot maps,
and each full rewired row is stored in the separate closed bank.
The output is the exact raw-gate prefix of the constructive tagged
closed circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutRawRowsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open PureCircuitFanoutRawPrepareRAM
open PureCircuitFanoutInputWireRecords
open PureCircuitFanoutInputPortPrefix
open PureCircuitFanoutInputPortStepRAM
open PureCircuitFanoutSlotPrefixAddresses
open PureCircuitFanoutClosedStoreRAM

def emitRewiredRawRow : Com :=
  .seq loadGateDescriptor
    (.seq prepareLoadedRawInputs storeClosedPreparedDescriptor)

private theorem slotMap_bounds {n gates : ℕ}
    (C : PureCircuit n gates) (g : Fin gates) :
    (firstSlotWords C).getD g.val 0 < C.fanoutSlotCount ∧
      (secondSlotWords C).getD g.val 0 < C.fanoutSlotCount := by
  have hRoom := inputWirePrefix_next_room C g
  rw [List.getD_eq_getElem _ _ (by simp [firstSlotWords]),
    List.getD_eq_getElem _ _ (by simp [secondSlotWords]),
    firstSlotWords_at, secondSlotWords_at]
  cases hgate : C.gate g <;>
    simp_all [PureGate.inputArity, secondSlotValue] <;> omega

/-- One physically loaded and rewired raw row matches the exact
constructive closed-circuit row at the same raw gate address. -/
theorem emitRewiredRawRow_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
    (hC : C.ProducerWellFormed) (g : Fin gates)
    (hB : 3 < B) (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => GateDescriptorArrays C σ ∧
        σ.vars "source.gate.i" = g.val ∧
        σ.vars "fanout.raw.wires" = n ∧
        σ.arrs "fanout.firstSlot" = firstSlotWords C ∧
        σ.arrs "fanout.secondSlot" = secondSlotWords C ∧
        ClosedDescriptorPrefixes C.closedCircuit g.val σ)
      emitRewiredRawRow
      (fun σ τ =>
        GateDescriptorArrays C τ ∧
        ClosedDescriptorPrefixes C.closedCircuit (g.val + 1) τ ∧
        τ.vars "source.gate.i" = g.val ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.arrs "fanout.firstSlot" = firstSlotWords C ∧
        τ.arrs "fanout.secondSlot" = secondSlotWords C ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      64 := by
  intro σ ⟨hRawσ, hgσ, hnσ, hFirstσ, hSecondσ, hPrefixσ⟩
  have hnB : n < B := by dsimp [PureCircuit.fanoutClosedWireCount] at hWire; omega
  have hgB : gates < B := by dsimp [PureCircuit.fanoutClosedGateCount] at hGate; omega
  obtain ⟨υ, rLoad, hRawGateυ, hRawυ, hgυ, _, _⟩ :=
    (loadGateDescriptor_spec C g hB hnB hgB) σ ⟨hRawσ, hgσ⟩
  have hnυ : υ.vars "fanout.raw.wires" = n := by
    rw [rLoad.frame_var "fanout.raw.wires" (by decide)]; exact hnσ
  have hFirstυ : υ.arrs "fanout.firstSlot" = firstSlotWords C := by
    rw [rLoad.frame_arr "fanout.firstSlot" (by decide)]; exact hFirstσ
  have hSecondυ : υ.arrs "fanout.secondSlot" = secondSlotWords C := by
    rw [rLoad.frame_arr "fanout.secondSlot" (by decide)]; exact hSecondσ
  obtain ⟨hFirstB, hSecondB⟩ := slotMap_bounds C g
  obtain ⟨θ, rPrepare, hgθ, h0θ, h1θ, haθ, huθ, hvθ, hwθ,
    hArraysθ, _, _⟩ :=
    (prepareLoadedRawInputs_spec (C.gate g) g C.fanoutSlotCount
      ((firstSlotWords C).getD g.val 0) ((secondSlotWords C).getD g.val 0)
      hB hgB (by simpa [PureCircuit.fanoutClosedWireCount] using hWire)
      hFirstB hSecondB)
      υ ⟨hRawGateυ, hgυ, hnυ,
        by simp [hFirstυ, firstSlotWords], by simp [hSecondυ, secondSlotWords],
        by simp [hFirstυ], by simp [hSecondυ]⟩
  let j := C.closedGateCode C.slotCode (.inl g)
  have hj : j.val = g.val := C.closedGateCode_raw_numeric g
  have hFields := C.closedRawGate_fields hC g
  dsimp only at hFields
  simp only [Prod.mk.injEq] at hFields
  rcases hFields with ⟨h0, h1, ha, hu, hv, hw⟩
  change tag0 (C.closedCircuit.gate j) = _ at h0
  change tag1 (C.closedCircuit.gate j) = _ at h1
  change arity (C.closedCircuit.gate j) = _ at ha
  change firstAddress (C.closedCircuit.gate j) = _ at hu
  change secondAddress (C.closedCircuit.gate j) = _ at hv
  change thirdAddress (C.closedCircuit.gate j) = _ at hw
  have hFirstAddress : (firstSlotWords C).getD g.val 0 =
      (C.slotCode (C.firstPortSlot g)).val := by
    rw [List.getD_eq_getElem _ _ (by simp [firstSlotWords]),
      firstSlotWords_eq_code]
  have hSecondAddress :
      (if tag1 (C.gate g) = 1 then n + 2 * (secondSlotWords C).getD g.val 0
        else secondAddress (C.gate g)) =
      (if tag1 (C.gate g) = 1 then
        n + 2 * (C.slotCode (C.lastPortSlot g)).val
        else secondAddress (C.gate g)) := by
    split_ifs with hNor
    · rw [List.getD_eq_getElem _ _ (by simp [secondSlotWords]),
        secondSlotWords_eq_code_of_nor C g hNor]
    · rfl
  have hRegsθ : DescriptorRegisters (C.closedCircuit.gate j) θ := by
    intro f
    cases f
    · simpa [DescriptorField.registerName, DescriptorField.value, h0] using h0θ
    · simpa [DescriptorField.registerName, DescriptorField.value, h1] using h1θ
    · simpa [DescriptorField.registerName, DescriptorField.value, ha] using haθ
    · rw [hFirstAddress] at huθ
      simpa only [DescriptorField.registerName, DescriptorField.value, hu] using huθ
    · rw [hSecondAddress] at hvθ
      simpa only [DescriptorField.registerName, DescriptorField.value, hv] using hvθ
    · simpa [DescriptorField.registerName, DescriptorField.value, hw] using hwθ
  have hPrefixθ : ClosedDescriptorPrefixes C.closedCircuit j.val θ := by
    intro f
    rw [hArraysθ, rLoad.frame_arr f.closedArrayName (by cases f <;> decide)]
    simpa [hj] using hPrefixσ f
  obtain ⟨τ, rStore, hPrefixτ, hgτ, _, _⟩ :=
    (storeClosedPreparedDescriptor_spec C.closedCircuit j hB hWire hGate)
      θ ⟨by simpa [hj] using hgθ, hRegsθ, hPrefixθ⟩
  have rAll : Run B emitRewiredRawRow σ τ 64 := by
    simpa [emitRewiredRawRow] using rLoad.seq (rPrepare.seq rStore)
  have hRawτ : GateDescriptorArrays C τ := by
    rcases hRawσ with ⟨h0, h1, ha, hu, hv, hw⟩
    exact ⟨(rAll.frame_arr _ (by decide)).trans h0,
      (rAll.frame_arr _ (by decide)).trans h1,
      (rAll.frame_arr _ (by decide)).trans ha,
      (rAll.frame_arr _ (by decide)).trans hu,
      (rAll.frame_arr _ (by decide)).trans hv,
      (rAll.frame_arr _ (by decide)).trans hw⟩
  refine ⟨τ, rAll, hRawτ, by simpa [hj] using hPrefixτ,
    by simpa [hj] using hgτ, ?_, ?_, ?_,
    rAll.frame_inp (by decide), rAll.out_eq (by decide)⟩
  · rw [rAll.frame_var "fanout.raw.wires" (by decide)]; exact hnσ
  · rw [rAll.frame_arr "fanout.firstSlot" (by decide)]; exact hFirstσ
  · rw [rAll.frame_arr "fanout.secondSlot" (by decide)]; exact hSecondσ

def emitRewiredRawAndAdvance : Com :=
  .seq emitRewiredRawRow
    (.assign "source.gate.i" (.add (.var "source.gate.i") (.lit 1)))

def emitAllRewiredRawRows : Com :=
  .seq (.assign "source.gate.i" (.lit 0))
    (.while (.lt (.var "source.gate.i") (.var "fanout.raw.gates"))
      emitRewiredRawAndAdvance)

/-- The entire physically rewired raw prefix is stored in the larger
closed bank before any expanded PURIFY rows are appended. -/
theorem emitAllRewiredRawRows_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
    (hC : C.ProducerWellFormed)
    (hB : 3 < B) (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => GateDescriptorArrays C σ ∧
        σ.vars "fanout.raw.gates" = gates ∧
        σ.vars "fanout.raw.wires" = n ∧
        σ.arrs "fanout.firstSlot" = firstSlotWords C ∧
        σ.arrs "fanout.secondSlot" = secondSlotWords C ∧
        ClosedDescriptorPrefixes C.closedCircuit 0 σ)
      emitAllRewiredRawRows
      (fun σ τ => GateDescriptorArrays C τ ∧
        ClosedDescriptorPrefixes C.closedCircuit gates τ ∧
        τ.vars "fanout.raw.gates" = gates ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.arrs "fanout.firstSlot" = firstSlotWords C ∧
        τ.arrs "fanout.secondSlot" = secondSlotWords C ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (72 * gates + 6) := by
  intro σ ⟨hRawσ, hgσ, hnσ, hFirstσ, hSecondσ, hPrefixσ⟩
  let I : Env → Prop := fun ρ =>
    ρ.vars "source.gate.i" ≤ gates ∧
    ρ.vars "fanout.raw.gates" = gates ∧
    ρ.vars "fanout.raw.wires" = n ∧
    GateDescriptorArrays C ρ ∧
    ρ.arrs "fanout.firstSlot" = firstSlotWords C ∧
    ρ.arrs "fanout.secondSlot" = secondSlotWords C ∧
    ClosedDescriptorPrefixes C.closedCircuit (ρ.vars "source.gate.i") ρ
  have hgB : gates < B := by dsimp [PureCircuit.fanoutClosedGateCount] at hGate; omega
  have hstep : Spec B (fun ρ => I ρ ∧ ρ.vars "source.gate.i" < gates)
      emitRewiredRawAndAdvance
      (fun ρ θ => I θ ∧ θ.vars "source.gate.i" = ρ.vars "source.gate.i" + 1)
      68 := by
    intro ρ ⟨⟨hle, hg, hn, hRaw, hFirst, hSecond, hPrefix⟩, hlt⟩
    let g : Fin gates := ⟨ρ.vars "source.gate.i", hlt⟩
    obtain ⟨υ, rRow, hRawυ, hPrefixυ, hgυ, hnυ, hFirstυ, hSecondυ, _, _⟩ :=
      (emitRewiredRawRow_spec C hC g hB hWire hGate)
        ρ ⟨hRaw, rfl, hn, hFirst, hSecond, hPrefix⟩
    have eNext : (Expr.add (.var "source.gate.i") (.lit 1)).evalB B υ =
        some (g.val + 1) := by
      exact evalB_bin (op := .add)
        (evalB_var_iff.mpr ⟨hgυ.symm, by rw [hgυ]; omega⟩)
        (evalB_lit (by omega : 1 < B)) (by change g.val + 1 < B; omega)
    let θ := υ.setVar "source.gate.i" (g.val + 1)
    have rAdvance : Run B
        (.assign "source.gate.i" (.add (.var "source.gate.i") (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using Run.assign eNext
    have rAll : Run B emitRewiredRawAndAdvance ρ θ 68 := by
      simpa [emitRewiredRawAndAdvance] using rRow.seq rAdvance
    have hIθ : I θ := by
      refine ⟨by simp [θ], ?_, by simpa [θ] using hnυ,
        by simpa [θ, GateDescriptorArrays] using hRawυ,
        by simpa [θ] using hFirstυ, by simpa [θ] using hSecondυ, ?_⟩
      · rw [rAll.frame_var "fanout.raw.gates" (by decide)]; exact hg
      · simpa [θ, ClosedDescriptorPrefixes] using hPrefixυ
    exact ⟨θ, rAll, hIθ, by simp [θ, g]⟩
  have hloop := Spec.forRangeZero "source.gate.i" "fanout.raw.gates"
    I gates 68 hgB (fun _ h => h.1) (fun _ h => h.2.1) hstep
  have hIzero : I (σ.setVar "source.gate.i" 0) := by
    exact ⟨by simp, by simpa using hgσ, by simpa using hnσ,
      by simpa [GateDescriptorArrays] using hRawσ,
      by simpa using hFirstσ, by simpa using hSecondσ,
      by simpa [ClosedDescriptorPrefixes] using hPrefixσ⟩
  obtain ⟨τ, rAll, ⟨_, hgτ, hnτ, hRawτ, hFirstτ, hSecondτ, hPrefixτ⟩, hiτ⟩ :=
    hloop σ hIzero
  exact ⟨τ, by simpa [emitAllRewiredRawRows] using rAll,
    hRawτ, by simpa [hiτ] using hPrefixτ, hgτ, hnτ, hFirstτ, hSecondτ,
    rAll.frame_inp (by decide), rAll.out_eq (by decide)⟩

end PureCircuitFanoutRawRowsRAM
end FairDivision.FE.Hardness
