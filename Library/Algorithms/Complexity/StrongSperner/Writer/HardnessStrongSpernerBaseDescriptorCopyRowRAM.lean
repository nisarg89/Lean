import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseDescriptorCopyCellRAM
import Mathlib.Tactic

/-!
# Six-field short-base-to-full descriptor row

Each row performs six fixed, bounded array reads and stores. The
short `base.*` arrays remain immutable, while the full-length
`source.*` arrays gain one exact gate row.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBaseDescriptorCopyRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseDescriptorCopyCellRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerDescriptorCellStoreRAM

/-- Six fixed source-column stores at the current base gate index. -/
def copyBaseDescriptorRow : Com :=
  .seq (copyBaseField .tag0)
    (.seq (copyBaseField .tag1)
      (.seq (copyBaseField .arity)
        (.seq (copyBaseField .first)
          (.seq (copyBaseField .second)
            (copyBaseField .third)))))

/-- One row extends the full-circuit prefix by one gate at cost 24. -/
theorem copyBaseDescriptorRow_spec
    {inputs outputs boolGates baseWires baseGates B : ℕ}
    (base : PureCircuit baseWires baseGates)
    (Q : FairDivision.FE.BoolCircuit
      inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (i : Fin baseGates)
    (hB : 3 < B)
    (hBaseGatesB : baseGates < B)
    (hFullWiresB :
      baseWires + boolGates * 9 < B) :
    let D := boolBlockRawCircuit
      base Q input zero one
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
  dsimp
  intro σ ⟨hBaseσ, hCursorσ, hPrefixσ⟩
  let D := boolBlockRawCircuit
    base Q input zero one
  have hLengthsσ : ∀ f : DescriptorField,
      (σ.arrs f.arrayName).length =
        baseGates + boolGates * 9 := by
    intro f
    have h := (hPrefixσ f).1
    simpa [DescriptorField.table] using h
  have hi (f : DescriptorField) : i.val < (f.table D).length := by
    rw [f.table_length]
    exact i.isLt.trans_le (by omega)
  let value (f : DescriptorField) := (f.table D)[i.val]'(hi f)
  let σ0 := σ.setArr "source.tag0" i.val
    (value .tag0)
  have r0 : Run B (copyBaseField .tag0)
      σ σ0 4 :=
    copyBaseField_run base Q input zero one
      .tag0 i σ hB hBaseGatesB
      hFullWiresB hBaseσ hCursorσ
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
    copyBaseField_run base Q input zero one
      .tag1 i σ0 hB hBaseGatesB
      hFullWiresB hBase0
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
    copyBaseField_run base Q input zero one
      .arity i σ1 hB hBaseGatesB
      hFullWiresB hBase1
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
    copyBaseField_run base Q input zero one
      .first i σ2 hB hBaseGatesB
      hFullWiresB hBase2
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
    copyBaseField_run base Q input zero one
      .second i σ3 hB hBaseGatesB
      hFullWiresB hBase3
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
    copyBaseField_run base Q input zero one
      .third i σ4 hB hBaseGatesB
      hFullWiresB hBase4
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

end StrongSpernerBaseDescriptorCopyRowRAM
end FairDivision.FE.Hardness
