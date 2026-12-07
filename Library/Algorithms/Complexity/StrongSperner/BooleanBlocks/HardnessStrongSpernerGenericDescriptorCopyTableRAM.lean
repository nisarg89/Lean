import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericDescriptorCopyRowRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseDescriptorCopyTableRAM
import Mathlib.Tactic

/-!
# Generic costed short-to-full descriptor prefix copy

This source theorem copies any exact old circuit descriptor table to
the prefix of an exact, longer circuit table when the six numeric
columns agree there. It will be used for both the free/PURIFY to
Boolean-block boundary and the preliminary to sorter boundary.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericDescriptorCopyTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseDescriptorCopyTableRAM
open StrongSpernerGenericDescriptorCopyRowRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerDescriptorCellStoreRAM

private def Invariant
    {oldWires oldGates newWires newGates : ℕ}
    (base : PureCircuit oldWires oldGates)
    (D : PureCircuit newWires newGates)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "source.gate.i" ≤ oldGates ∧
    ρ.vars "base.gate.count" = oldGates ∧
    BaseDescriptorArrays base ρ ∧
    DescriptorPrefixes D
      (ρ.vars "source.gate.i") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

/-- Exact generic prefix copy with six stores and one increment per
old gate. The short bank has `oldGates` cells; each final source bank
has `newGates` cells throughout. -/
theorem copyAllBaseDescriptors_general_spec
    {oldWires oldGates newWires newGates B : ℕ}
    (base : PureCircuit oldWires oldGates)
    (D : PureCircuit newWires newGates)
    (hGateCount : oldGates ≤ newGates)
    (hDescriptorPrefix : ∀ (f : DescriptorField) (i : Fin oldGates),
      (f.table D)[i.val]'(by rw [f.table_length]; exact i.isLt.trans_le hGateCount) =
        (f.table base)[i.val]'(by rw [f.table_length]; exact i.isLt))
    (hB : 3 < B)
    (hOldGatesB : oldGates < B)
    (hNewWiresB : newWires < B) :
    Spec B
      (fun σ =>
        σ.vars "base.gate.count" = oldGates ∧
        BaseDescriptorArrays base σ ∧
        DescriptorPrefixes D 0 σ)
      copyAllBaseDescriptors
      (fun σ τ =>
        τ.vars "source.gate.i" = oldGates ∧
        BaseDescriptorArrays base τ ∧
        DescriptorPrefixes D oldGates τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (32 * oldGates + 6) := by
  intro σ ⟨hLimitσ, hBaseσ,
    hPrefixσ⟩
  let I := Invariant base D σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "source.gate.i" < oldGates)
      copyBaseDescriptorBody
      (fun ρ θ => I θ ∧
        θ.vars "source.gate.i" =
          ρ.vars "source.gate.i" + 1)
      28 := by
    intro ρ ⟨⟨hle, hLimitρ,
      hBaseρ, hPrefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "source.gate.i"
    let i : Fin oldGates := ⟨k, hlt⟩
    obtain ⟨υ, rRow, hBaseυ,
      hCursorυ, hPrefixυ,
      hinυ, houtυ⟩ :=
      (copyBaseDescriptorRow_general_spec
        base D hGateCount hDescriptorPrefix i
        hB hOldGatesB hNewWiresB)
        ρ ⟨hBaseρ, rfl,
          hPrefixρ⟩
    have eNext :
        (Expr.add (.var "source.gate.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add, hCursorυ, i] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "source.gate.i")
            (by simpa [hCursorυ] using
              i.isLt.trans hOldGatesB))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCursorυ,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := υ.setVar "source.gate.i"
      (k + 1)
    have rIncrement : Run B
        (.assign "source.gate.i"
          (.add (.var "source.gate.i")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody : Run B
        copyBaseDescriptorBody ρ θ 28 := by
      simpa [copyBaseDescriptorBody]
        using rRow.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "base.gate.count" (by decide)]
        exact hLimitρ
      · simpa [θ, Env.setVar, baseDescriptorArrays_iff]
          using hBaseυ
      · simpa [θ, Env.setVar, DescriptorPrefixes, i]
          using hPrefixυ
      · exact rBody.frame_inp
          (by decide) |>.trans hinρ
      · exact rBody.out_eq
          (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "source.gate.i" ≤
        oldGates := fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "base.gate.count" =
        oldGates := fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "source.gate.i" "base.gate.count"
    I oldGates 28 hOldGatesB
    hle hcount hstep
  have hpre : I
      (σ.setVar "source.gate.i" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hLimitσ
    · simpa [Env.setVar, baseDescriptorArrays_iff] using hBaseσ
    · simpa [Env.setVar, DescriptorPrefixes] using hPrefixσ
    · simp [Env.setVar]
    · simp [Env.setVar]
  obtain ⟨τ, hr, hIτ,
    hCursorτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, hBaseτ, hPrefixτ,
      hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [copyAllBaseDescriptors]
      using hr,
    hCursorτ, hBaseτ,
    by simpa [hCursorτ] using
      hPrefixτ,
    hinτ, houtτ⟩

end StrongSpernerGenericDescriptorCopyTableRAM
end FairDivision.FE.Hardness
