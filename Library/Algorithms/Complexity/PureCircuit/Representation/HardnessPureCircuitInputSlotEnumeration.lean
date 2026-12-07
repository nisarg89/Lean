import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSize
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Finset.Card

/-!
# Executable gate-major enumeration of Pure-Circuit input ports

A raw gate has one or two ordered input ports.  We enumerate gates in
address order and then their ports in address order.  Both loops use
`List.finRange`; the enumeration therefore supports a physical counted
producer and does not choose a representative of a finite-set quotient.
This one enumeration supplies both the dense slot code and each wire's
filtered PURIFY-comb order.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- All ordered raw gate-input ports, in gate-major order. -/
def allInputSlots : List C.InputSlot :=
  (List.finRange gates).flatMap fun gate =>
    (List.finRange (C.gate gate).inputArity).map
      (fun port => (⟨gate, port⟩ : C.InputSlot))

/-- No physical port address occurs twice. -/
theorem allInputSlots_nodup : C.allInputSlots.Nodup := by
  unfold allInputSlots
  apply List.nodup_flatMap.2
  refine ⟨?_, (List.nodup_finRange gates).imp ?_⟩
  · intro gate _
    apply (List.nodup_finRange (C.gate gate).inputArity).map
    intro left right h
    have hport := (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq hport
  · intro left right hne slot hleft hright
    obtain ⟨leftPort, _, hleft⟩ := List.mem_map.mp hleft
    obtain ⟨rightPort, _, hright⟩ := List.mem_map.mp hright
    apply hne
    exact (congrArg Sigma.fst hleft).trans
      (congrArg Sigma.fst hright).symm

/-- Each input port is reached by the two explicit finite loops. -/
theorem mem_allInputSlots (slot : C.InputSlot) :
    slot ∈ C.allInputSlots := by
  obtain ⟨gate, port⟩ := slot
  apply List.mem_flatMap.mpr
  refine ⟨gate, by simp, ?_⟩
  exact List.mem_map.mpr ⟨port, by simp, rfl⟩

/-- The gate-major list has the same slot count used by the tagged
circuit's exact finite allocation formulas. -/
theorem allInputSlots_length :
    C.allInputSlots.length = C.fanoutSlotCount := by
  have h := Fintype.card_congr
    (List.Nodup.getEquivOfForallMemList C.allInputSlots
      C.allInputSlots_nodup C.mem_allInputSlots)
  simpa [fanoutSlotCount] using h

/-- At most two physical input occurrences per raw gate. -/
theorem allInputSlots_length_le_twice_gates :
    C.allInputSlots.length ≤ 2 * gates := by
  rw [C.allInputSlots_length]
  exact C.inputSlot_card_le_twice_gates

end PureCircuit
end FairDivision.FE.Hardness
