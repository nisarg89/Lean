import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseDescriptorCopyRowRAM
import Mathlib.Tactic

/-!
# Generic six-field physical prefix copy row

The costed six-store row is independent of how the larger circuit was
constructed. Its only semantic input is exact agreement of the old
six-field table with the larger table's prefix.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericDescriptorCopyRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseDescriptorCopyRowRAM
open StrongSpernerBaseDescriptorCopyCellRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerDescriptorCellStoreRAM

/-- Generic exact six-field copy row, with the same fixed command and
24-step bound as the Boolean-block special case. -/
theorem copyBaseDescriptorRow_general_spec
    {oldWires oldGates newWires newGates B : ℕ}
    (base : PureCircuit oldWires oldGates)
    (D : PureCircuit newWires newGates)
    (hGateCount : oldGates ≤ newGates)
    (hDescriptorPrefix : ∀ (f : DescriptorField) (i : Fin oldGates),
      (f.table D)[i.val]'(by rw [f.table_length]; exact i.isLt.trans_le hGateCount) =
        (f.table base)[i.val]'(by rw [f.table_length]; exact i.isLt))
    (i : Fin oldGates)
    (hB : 3 < B)
    (hOldGatesB : oldGates < B)
    (hNewWiresB : newWires < B) :
    Spec B
      (fun σ =>
        BaseDescriptorArrays base σ ∧
        σ.vars "source.gate.i" = i.val ∧
        DescriptorPrefixes D i.val σ)
      copyBaseDescriptorRow
      (fun σ τ =>
        BaseDescriptorArrays base τ ∧
        τ.vars "source.gate.i" = i.val ∧
        DescriptorPrefixes D (i.val + 1) τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      24 := by
  intro σ ⟨hBaseσ, hCursorσ, hPrefixσ⟩
  have hLengthsσ : ∀ f : DescriptorField,
      (σ.arrs f.arrayName).length =
        newGates := by
    intro f
    have h := (hPrefixσ f).1
    simpa [DescriptorField.table] using h
  have hi (f : DescriptorField) : i.val < (f.table D).length := by
    rw [f.table_length]
    exact i.isLt.trans_le hGateCount
  let value (f : DescriptorField) := (f.table D)[i.val]'(hi f)
  let σ0 := σ.setArr "source.tag0" i.val
    (value .tag0)
  have r0 : Run B (copyBaseField .tag0)
      σ σ0 4 :=
    copyBaseField_run_general base D
      hGateCount hDescriptorPrefix
      .tag0 i σ hB hOldGatesB
      hNewWiresB hBaseσ hCursorσ
      (hLengthsσ .tag0)
  have hBase0 : BaseDescriptorArrays base σ0 :=
    baseDescriptorArrays_setSource base σ
      .tag0 i.val _ hBaseσ
  have hLengths0 := sourceLengths_setSource
    σ .tag0 i.val (value .tag0) _ hLengthsσ
  let σ1 := σ0.setArr "source.tag1" i.val
    (value .tag1)
  have r1 : Run B (copyBaseField .tag1)
      σ0 σ1 4 :=
    copyBaseField_run_general base D
      hGateCount hDescriptorPrefix
      .tag1 i σ0 hB hOldGatesB
      hNewWiresB hBase0
      (by simpa [σ0, Env.setArr] using hCursorσ)
      (hLengths0 .tag1)
  have hBase1 : BaseDescriptorArrays base σ1 :=
    baseDescriptorArrays_setSource base σ0
      .tag1 i.val _ hBase0
  have hLengths1 := sourceLengths_setSource
    σ0 .tag1 i.val (value .tag1) _ hLengths0
  let σ2 := σ1.setArr "source.arity" i.val
    (value .arity)
  have r2 : Run B (copyBaseField .arity)
      σ1 σ2 4 :=
    copyBaseField_run_general base D
      hGateCount hDescriptorPrefix
      .arity i σ1 hB hOldGatesB
      hNewWiresB hBase1
      (by simpa [σ1, σ0, Env.setArr]
        using hCursorσ)
      (hLengths1 .arity)
  have hBase2 : BaseDescriptorArrays base σ2 :=
    baseDescriptorArrays_setSource base σ1
      .arity i.val _ hBase1
  have hLengths2 := sourceLengths_setSource
    σ1 .arity i.val (value .arity) _ hLengths1
  let σ3 := σ2.setArr "source.first" i.val
    (value .first)
  have r3 : Run B (copyBaseField .first)
      σ2 σ3 4 :=
    copyBaseField_run_general base D
      hGateCount hDescriptorPrefix
      .first i σ2 hB hOldGatesB
      hNewWiresB hBase2
      (by simpa [σ2, σ1, σ0, Env.setArr]
        using hCursorσ)
      (hLengths2 .first)
  have hBase3 : BaseDescriptorArrays base σ3 :=
    baseDescriptorArrays_setSource base σ2
      .first i.val _ hBase2
  have hLengths3 := sourceLengths_setSource
    σ2 .first i.val (value .first) _ hLengths2
  let σ4 := σ3.setArr "source.second" i.val
    (value .second)
  have r4 : Run B (copyBaseField .second)
      σ3 σ4 4 :=
    copyBaseField_run_general base D
      hGateCount hDescriptorPrefix
      .second i σ3 hB hOldGatesB
      hNewWiresB hBase3
      (by simpa [σ3, σ2, σ1, σ0,
        Env.setArr] using hCursorσ)
      (hLengths3 .second)
  have hBase4 : BaseDescriptorArrays base σ4 :=
    baseDescriptorArrays_setSource base σ3
      .second i.val _ hBase3
  have hLengths4 := sourceLengths_setSource
    σ3 .second i.val (value .second) _ hLengths3
  let τ := σ4.setArr "source.third" i.val
    (value .third)
  have r5 : Run B (copyBaseField .third)
      σ4 τ 4 :=
    copyBaseField_run_general base D
      hGateCount hDescriptorPrefix
      .third i σ4 hB hOldGatesB
      hNewWiresB hBase4
      (by simpa [σ4, σ3, σ2,
        σ1, σ0, Env.setArr]
        using hCursorσ)
      (hLengths4 .third)
  have hBaseτ : BaseDescriptorArrays base τ :=
    baseDescriptorArrays_setSource base σ4
      .third i.val _ hBase4
  have hPrefixτ : DescriptorPrefixes D
      (i.val + 1) τ := by
    intro f
    have hStep := MarketTagArrayPrefix.PrefixFilled.step
      (f.table D) (σ.arrs f.arrayName)
      i.val (hPrefixσ f) (hi f)
    cases f <;>
      simpa [τ, σ4, σ3, σ2, σ1, σ0, value,
        Env.setArr,
        DescriptorField.arrayName]
        using hStep
  refine ⟨τ, ?_, hBaseτ, ?_,
    hPrefixτ, ?_, ?_⟩
  · simpa [copyBaseDescriptorRow,
      Nat.add_assoc] using
        r0.seq (r1.seq (r2.seq
          (r3.seq (r4.seq r5))))
  · simpa [τ, σ4, σ3, σ2,
      σ1, σ0, Env.setArr]
      using hCursorσ
  · simp [τ, σ4, σ3, σ2, σ1,
      σ0, Env.setArr]
  · simp [τ, σ4, σ3, σ2, σ1,
      σ0, Env.setArr]

end StrongSpernerGenericDescriptorCopyRowRAM
end FairDivision.FE.Hardness
