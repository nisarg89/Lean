import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterComparatorFieldsRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# One physical five-gate comparator slot in the final circuit bank

The selector fills six scalar fields and the common descriptor store
writes them at the current gate index.  The local theorem is generic
in the surrounding circuit: its only semantic premise identifies the
current address with the appropriate gate of the manuscript's sorter.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterComparatorGateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterComparatorNumeric
open StrongSpernerSorterComparatorFieldsRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

def emitSorterComparatorGate : Com :=
  .seq chooseSorterComparatorFields
    storePreparedDescriptor

private theorem tuple_descriptorRegisters
    {wires : ℕ} (g : PureGate wires)
    (τ : Env)
    (h : (τ.vars "gate.bit0",
          τ.vars "gate.bit1",
          τ.vars "gate.arity",
          τ.vars "gate.u",
          τ.vars "gate.v",
          τ.vars "gate.w") =
        (tag0 g, tag1 g, arity g,
         firstAddress g, secondAddress g,
         thirdAddress g)) :
    DescriptorRegisters g τ := by
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨h0, h1, ha, hu, hv, hw⟩
  intro f
  cases f with
  | tag0 => exact h0
  | tag1 => exact h1
  | arity => exact ha
  | first => exact hu
  | second => exact hv
  | third => exact hw

/-- A physical comparator slot extends every descriptor column by
exactly one manuscript gate, leaving both tapes unchanged. -/
theorem emitSorterComparatorGate_spec
    {wires G B : ℕ}
    (C : PureCircuit wires G)
    (i : Fin G)
    (left right : Fin wires)
    (out : Fin 5 → Fin wires)
    (base : ℕ) (slot : Fin 5)
    (hB : 5 < B)
    (hWiresB : wires < B)
    (hGB : G < B)
    (hout : ∀ s : Fin 5,
      (out s).val = base + s.val)
    (hgate : C.gate i =
      pureComparatorGate left right out slot) :
    Spec B
      (fun σ =>
        Prepared left.val right.val base
          slot.val σ ∧
        σ.vars "source.gate.i" = i.val ∧
        DescriptorPrefixes C i.val σ)
      emitSorterComparatorGate
      (fun σ τ =>
        DescriptorPrefixes C (i.val + 1) τ ∧
        τ.vars "source.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      46 := by
  intro σ ⟨hprep, hcursor, hprefix⟩
  have hleft : left.val < B :=
    left.isLt.trans hWiresB
  have hright : right.val < B :=
    right.isLt.trans hWiresB
  have hbase : base + 4 < B := by
    simpa [hout 4] using
      (out 4).isLt.trans hWiresB
  obtain ⟨υ, rFields, htuple,
    harr, hin, houtTape⟩ :=
    (chooseSorterComparatorFields_spec
      left.val right.val base B slot hB
      hleft hright hbase) σ hprep
  have htyped :=
    comparatorDescriptor_typed left right
      out base hout slot
  have hregs : DescriptorRegisters
      (C.gate i) υ := by
    rw [hgate]
    apply tuple_descriptorRegisters
    calc
      (υ.vars "gate.bit0", υ.vars "gate.bit1",
       υ.vars "gate.arity", υ.vars "gate.u",
       υ.vars "gate.v", υ.vars "gate.w") =
          (let d := comparatorDescriptor left.val
            right.val base slot.val
           (d.tag0, d.tag1, d.arity,
            d.first, d.second, d.third)) := htuple
      _ = (tag0 (pureComparatorGate left right out slot),
           tag1 (pureComparatorGate left right out slot),
           arity (pureComparatorGate left right out slot),
           firstAddress (pureComparatorGate left right out slot),
           secondAddress (pureComparatorGate left right out slot),
           thirdAddress (pureComparatorGate left right out slot)) := by
        rw [htyped]
        rfl
  have hcursorυ :
      υ.vars "source.gate.i" = i.val := by
    rw [rFields.frame_var
      "source.gate.i" (by decide)]
    exact hcursor
  have hprefixυ : DescriptorPrefixes C i.val υ := by
    intro f
    simpa [harr] using hprefix f
  obtain ⟨τ, rStore, hprefixτ,
    hcursorτ, hinτ, houtτ⟩ :=
    (storePreparedDescriptor_spec C i
      (by omega : 3 < B) hWiresB hGB)
      υ ⟨hcursorυ, hregs, hprefixυ⟩
  exact ⟨τ,
    by simpa [emitSorterComparatorGate]
      using rFields.seq rStore,
    hprefixτ, hcursorτ,
    by simpa [hin] using hinτ,
    by simpa [houtTape] using houtτ⟩

end StrongSpernerSorterComparatorGateRAM
end FairDivision.FE.Hardness
