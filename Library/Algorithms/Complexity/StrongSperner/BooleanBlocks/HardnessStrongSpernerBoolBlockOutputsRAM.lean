import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockBaseRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockOutRolesRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockOutAddressRAM
import Mathlib.Tactic

/-!
# Physical output-role bank for one Boolean nine-gate block

A fixed command computes the block base, all nine fresh-wire role
registers, and the current slot's output address. It is independent
of the Boolean gate kind.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockOutputsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBoolBlockBaseRAM
open StrongSpernerBoolBlockOutRolesRAM
open StrongSpernerBoolBlockOutAddressRAM

def prepareBoolBlockOutputs : Com :=
  .seq prepareBoolBlockBase
    (.seq prepareAllOutRoles
      prepareCurrentBlockOutput)

theorem prepareBoolBlockOutputs_spec
    (B base gate slot : ℕ)
    (hB : 9 < B)
    (hslot : slot < 9)
    (hwhole : base + 9 * gate + 8 < B) :
    Spec B
      (fun σ =>
        σ.vars "block.baseWires" = base ∧
        σ.vars "raw.gate.i" = gate ∧
        σ.vars "block.slot" = slot)
      prepareBoolBlockOutputs
      (fun σ τ =>
        τ.vars "block.base" = base + 9 * gate ∧
        (∀ s : Fin 9,
          τ.vars (outRole s).name =
            base + 9 * gate + s.val) ∧
        τ.vars "block.out" =
          base + 9 * gate + slot ∧
        τ.vars "block.baseWires" = base ∧
        τ.vars "raw.gate.i" = gate ∧
        τ.vars "block.slot" = slot ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      46 := by
  intro σ ⟨hbaseσ, hgateσ, hslotσ⟩
  obtain ⟨υ, hrBase, hbaseυ,
    hbaseWiresυ, hgateυ,
    harrυ, hinυ, houtυ⟩ :=
    (prepareBoolBlockBase_spec B base gate
      hB hwhole) σ ⟨hbaseσ, hgateσ⟩
  have hslotυ : υ.vars "block.slot" = slot := by
    rw [hrBase.frame_var "block.slot" (by decide)]
    exact hslotσ
  obtain ⟨θ, hrRoles, hrolesθ, hbaseθ,
    harrθ, hinθ, houtθ⟩ :=
    (prepareAllOutRoles_spec B
      (base + 9 * gate) hwhole)
      υ hbaseυ
  have hslotθ : θ.vars "block.slot" = slot := by
    rw [hrRoles.frame_var "block.slot" (by decide)]
    exact hslotυ
  have hslotB : slot < B := by omega
  have houtputB : base + 9 * gate + slot < B := by
    omega
  obtain ⟨τ, hrCurrent, houtτ,
    hbaseτ, hslotτ, harrτ,
    hinτ, houtTapeτ⟩ :=
    (prepareCurrentBlockOutput_spec B
      (base + 9 * gate) slot
      (by omega) hslotB houtputB)
      θ ⟨hbaseθ, hslotθ⟩
  have hrolesτ : ∀ s : Fin 9,
      τ.vars (outRole s).name =
        base + 9 * gate + s.val := by
    intro s
    rw [hrCurrent.frame_var (outRole s).name
      (by fin_cases s <;> decide)]
    exact hrolesθ s
  have hbaseWiresτ :
      τ.vars "block.baseWires" = base := by
    rw [hrCurrent.frame_var "block.baseWires"
      (by decide),
      hrRoles.frame_var "block.baseWires"
        (by decide)]
    exact hbaseWiresυ
  have hgateτ : τ.vars "raw.gate.i" = gate := by
    rw [hrCurrent.frame_var "raw.gate.i"
      (by decide),
      hrRoles.frame_var "raw.gate.i"
        (by decide)]
    exact hgateυ
  refine ⟨τ, ?_, hbaseτ, hrolesτ,
    houtτ, hbaseWiresτ, hgateτ,
    hslotτ, ?_, ?_, ?_⟩
  · simpa [prepareBoolBlockOutputs] using
      hrBase.seq (hrRoles.seq hrCurrent)
  · rw [harrτ, harrθ, harrυ]
  · rw [hinτ, hinθ, hinυ]
  · rw [houtTapeτ, houtθ, houtυ]

end StrongSpernerBoolBlockOutputsRAM
end FairDivision.FE.Hardness
