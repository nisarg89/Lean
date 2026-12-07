import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputPortPrefix
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorRAM
import Mathlib.Tactic

/-!
# Complete physical enumeration of raw gate-input ports

A fixed loop loads each raw gate, appends its one/two old-wire input
addresses, and stores its dedicated first/second slot addresses.
The resulting occurrence bank has the shared executable gate-major
order.  All three arrays are produced by this program from the raw
six-column descriptor bank; none is preloaded.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutInputPortLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGateDescriptorRAM
open PureCircuitFanoutInputWireRecords
open PureCircuitFanoutInputPortStepRAM
open PureCircuitFanoutInputPortPrefix
open MarketTagArrayPrefix

def enumerateInputPortBody : Com :=
  .seq loadGateDescriptor
    (.seq appendLoadedInputPorts
      (.assign "source.gate.i" (.add (.var "source.gate.i") (.lit 1))))

def enumerateInputPorts : Com :=
  .seq (.assign "fanout.slot.count" (.lit 0))
    (.seq (.assign "source.gate.i" (.lit 0))
      (.while (.lt (.var "source.gate.i") (.var "fanout.raw.gates"))
        enumerateInputPortBody))

private theorem rawArrays_frame
    {n gates B cost : ℕ} {cmd : Com} {σ τ : Env}
    (C : PureCircuit n gates) (r : Run B cmd σ τ cost)
    (h : GateDescriptorArrays C σ)
    (h0 : "source.tag0" ∉ cmd.warrs)
    (h1 : "source.tag1" ∉ cmd.warrs)
    (ha : "source.arity" ∉ cmd.warrs)
    (hu : "source.first" ∉ cmd.warrs)
    (hv : "source.second" ∉ cmd.warrs)
    (hw : "source.third" ∉ cmd.warrs) :
    GateDescriptorArrays C τ := by
  rcases h with ⟨hTag0, hTag1, hArity, hFirst, hSecond, hThird⟩
  exact ⟨(r.frame_arr _ h0).trans hTag0,
    (r.frame_arr _ h1).trans hTag1,
    (r.frame_arr _ ha).trans hArity,
    (r.frame_arr _ hu).trans hFirst,
    (r.frame_arr _ hv).trans hSecond,
    (r.frame_arr _ hw).trans hThird⟩

/-- Exact source-wire and per-gate slot-map banks, obtained in one
linear pass over the original raw gate descriptors. -/
theorem enumerateInputPorts_spec
    {n gates B : ℕ} (C : PureCircuit n gates)
    (hB : 3 < B) (hn : n < B) (hG : gates < B)
    (hSlots : C.fanoutSlotCount < B) :
    Spec B
      (fun σ => GateDescriptorArrays C σ ∧
        σ.vars "fanout.raw.gates" = gates ∧
        (σ.arrs "fanout.slotWire").length = C.fanoutSlotCount ∧
        (σ.arrs "fanout.firstSlot").length = gates ∧
        (σ.arrs "fanout.secondSlot").length = gates)
      enumerateInputPorts
      (fun σ τ =>
        GateDescriptorArrays C τ ∧
        τ.arrs "fanout.slotWire" = inputWireWords C ∧
        τ.arrs "fanout.firstSlot" = firstSlotWords C ∧
        τ.arrs "fanout.secondSlot" = secondSlotWords C ∧
        τ.vars "fanout.slot.count" = C.fanoutSlotCount ∧
        τ.vars "fanout.raw.gates" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (50 * gates + 8) := by
  intro σ ⟨hRawσ, hCountσ, hSlotLengthσ, hFirstLengthσ, hSecondLengthσ⟩
  let I : Env → Prop := fun ρ =>
    ρ.vars "source.gate.i" ≤ gates ∧
    ρ.vars "fanout.raw.gates" = gates ∧
    GateDescriptorArrays C ρ ∧
    ρ.vars "fanout.slot.count" =
      (inputWirePrefix C (ρ.vars "source.gate.i")).length ∧
    PrefixFilled (inputWireWords C) (ρ.arrs "fanout.slotWire")
      (inputWirePrefix C (ρ.vars "source.gate.i")).length ∧
    PrefixFilled (firstSlotWords C) (ρ.arrs "fanout.firstSlot")
      (ρ.vars "source.gate.i") ∧
    PrefixFilled (secondSlotWords C) (ρ.arrs "fanout.secondSlot")
      (ρ.vars "source.gate.i")
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "source.gate.i" < gates)
      enumerateInputPortBody
      (fun ρ θ => I θ ∧ θ.vars "source.gate.i" = ρ.vars "source.gate.i" + 1)
      46 := by
    intro ρ ⟨⟨hle, hGateCount, hRawρ, hSlotCount, hSlotPrefix,
      hFirstPrefix, hSecondPrefix⟩, hlt⟩
    let k := ρ.vars "source.gate.i"
    let g : Fin gates := ⟨k, hlt⟩
    let offset := (inputWirePrefix C k).length
    obtain ⟨υ, rLoad, hGateυ, hRawυ, hgυ, _, _⟩ :=
      (loadGateDescriptor_spec C g hB hn hG) ρ ⟨hRawρ, rfl⟩
    have hCountυ : υ.vars "fanout.slot.count" = offset := by
      rw [rLoad.frame_var "fanout.slot.count" (by decide)]
      exact hSlotCount
    have hSlotLengthυ : (υ.arrs "fanout.slotWire").length = C.fanoutSlotCount := by
      rw [rLoad.frame_arr "fanout.slotWire" (by decide), hSlotPrefix.1,
        inputWireWords_length]
    have hFirstLengthυ : (υ.arrs "fanout.firstSlot").length = gates := by
      rw [rLoad.frame_arr "fanout.firstSlot" (by decide), hFirstPrefix.1]
      simp [firstSlotWords]
    have hSecondLengthυ : (υ.arrs "fanout.secondSlot").length = gates := by
      rw [rLoad.frame_arr "fanout.secondSlot" (by decide), hSecondPrefix.1]
      simp [secondSlotWords]
    obtain ⟨θ, rAppend, hWireθ, hFirstθ, hSecondθ, hCountθ, hgθ, _, _⟩ :=
      (appendLoadedInputPorts_spec (C.gate g) g offset C.fanoutSlotCount
        hB hn hG hSlots (inputWirePrefix_next_room C g))
        υ ⟨hGateυ, hgυ, hCountυ, hSlotLengthυ, hFirstLengthυ, hSecondLengthυ⟩
    have hWirePrefixυ : PrefixFilled (inputWireWords C)
        (υ.arrs "fanout.slotWire") offset := by
      rw [rLoad.frame_arr "fanout.slotWire" (by decide)]
      exact hSlotPrefix
    have hWirePrefixθ : PrefixFilled (inputWireWords C)
        (θ.arrs "fanout.slotWire") (offset + (C.gate g).inputArity) := by
      rw [hWireθ]
      apply appendPortCells_prefix (C.gate g)
        (inputWireWords C) (υ.arrs "fanout.slotWire")
        (inputWirePrefix C k) (inputWireSuffix C (k + 1))
      · rw [inputWireWords_split C k, inputWireSuffix_step C k hlt]
        simp only [List.append_assoc, g]
      · exact hWirePrefixυ
    have hFirstPrefixθ : PrefixFilled (firstSlotWords C)
        (θ.arrs "fanout.firstSlot") (k + 1) := by
      rw [hFirstθ, rLoad.frame_arr "fanout.firstSlot" (by decide)]
      have hFirstIndex : k < (firstSlotWords C).length := by
        simpa [firstSlotWords] using hlt
      have hFirstValue : (firstSlotWords C)[k]'hFirstIndex = offset := by
        simpa only [g, offset] using firstSlotWords_at C g
      rw [← hFirstValue]
      exact PrefixFilled.step _ _ k hFirstPrefix hFirstIndex
    have hSecondPrefixθ : PrefixFilled (secondSlotWords C)
        (θ.arrs "fanout.secondSlot") (k + 1) := by
      rw [hSecondθ, rLoad.frame_arr "fanout.secondSlot" (by decide)]
      have hSecondIndex : k < (secondSlotWords C).length := by
        simpa [secondSlotWords] using hlt
      have hSecondValue : (secondSlotWords C)[k]'hSecondIndex =
          secondSlotValue (C.gate g) offset := by
        simpa only [g, offset] using secondSlotWords_at C g
      rw [← hSecondValue]
      exact PrefixFilled.step _ _ k hSecondPrefix hSecondIndex
    have hRawθ := rawArrays_frame C rAppend hRawυ
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hNewLength : (inputWirePrefix C (k + 1)).length =
        offset + (C.gate g).inputArity := by
      rw [inputWirePrefix_step C k hlt, List.length_append, inputWireRecord_length]
    have eNext : (Expr.add (.var "source.gate.i") (.lit 1)).evalB B θ =
        some (k + 1) := by
      have hgθk : θ.vars "source.gate.i" = k := by
        simpa only [g] using hgθ
      have eIndex : (Expr.var "source.gate.i").evalB B θ = some k := by
        simpa only [hgθk] using
          (evalB_var (B := B) (σ := θ) (x := "source.gate.i")
            (by rw [hgθk]; omega))
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eIndex
          (evalB_lit (by omega : 1 < B)) (by omega : k + 1 < B))
    let κ := θ.setVar "source.gate.i" (k + 1)
    have rAdvance : Run B
        (.assign "source.gate.i" (.add (.var "source.gate.i") (.lit 1))) θ κ 4 := by
      simpa [κ, Expr.size] using Run.assign eNext
    have rAll : Run B enumerateInputPortBody ρ κ 46 := by
      simpa [enumerateInputPortBody] using rLoad.seq (rAppend.seq rAdvance)
    have hRawκ := rawArrays_frame C rAdvance hRawθ
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hIκ : I κ := by
      refine ⟨by simp [κ]; omega, ?_, hRawκ, ?_, ?_, ?_, ?_⟩
      · rw [rAll.frame_var "fanout.raw.gates" (by decide)]
        exact hGateCount
      · simpa [κ, hNewLength] using hCountθ
      · simpa [κ, hNewLength] using hWirePrefixθ
      · simpa [κ] using hFirstPrefixθ
      · simpa [κ] using hSecondPrefixθ
    exact ⟨κ, rAll, hIκ, by simp [κ, k]⟩
  let υ := σ.setVar "fanout.slot.count" 0
  have rZero : Run B (.assign "fanout.slot.count" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign (evalB_lit (by omega : 0 < B))
  have hloop := Spec.forRangeZero "source.gate.i" "fanout.raw.gates"
    I gates 46 hG (fun _ h => h.1) (fun _ h => h.2.1) hstep
  have hIzero : I (υ.setVar "source.gate.i" 0) := by
    refine ⟨by simp, by simpa [υ] using hCountσ, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [υ, GateDescriptorArrays] using hRawσ
    · simp [υ, inputWirePrefix_zero]
    · apply PrefixFilled.zero
      simpa [υ, inputWireWords_length] using hSlotLengthσ
    · apply PrefixFilled.zero
      simpa [υ, firstSlotWords] using hFirstLengthσ
    · apply PrefixFilled.zero
      simpa [υ, secondSlotWords] using hSecondLengthσ
  obtain ⟨τ, rLoop, ⟨_, hCountτ, hRawτ, hSlotsτ,
    hWirePrefixτ, hFirstPrefixτ, hSecondPrefixτ⟩, hgτ⟩ := hloop υ hIzero
  refine ⟨τ, ?_, hRawτ, ?_, ?_, ?_, ?_, hCountτ, ?_, ?_⟩
  · simpa only [enumerateInputPorts] using
      (rZero.seq rLoop).mono (K' := 50 * gates + 8) (by omega)
  · apply PrefixFilled.finish
    simpa [hgτ, inputWirePrefix_finish] using hWirePrefixτ
  · apply PrefixFilled.finish
    simpa [hgτ, firstSlotWords] using hFirstPrefixτ
  · apply PrefixFilled.finish
    simpa [hgτ, secondSlotWords] using hSecondPrefixτ
  · simpa [hgτ, inputWirePrefix_finish, inputWireWords_length] using hSlotsτ
  · rw [rLoop.frame_inp (by decide), rZero.frame_inp (by decide)]
  · rw [rLoop.out_eq (by decide), rZero.out_eq (by decide)]

end PureCircuitFanoutInputPortLoopRAM
end FairDivision.FE.Hardness
