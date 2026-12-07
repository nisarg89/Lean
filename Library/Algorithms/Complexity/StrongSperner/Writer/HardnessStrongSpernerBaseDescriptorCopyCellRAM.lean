import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseSeparateBankRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseDescriptorPrefix
import Mathlib.Tactic

/-!
# One physical short-base-to-full descriptor column copy

A fixed store reads a descriptor value from the short `base.*` bank
and writes the same value at its unchanged gate address in the
full-length `source.*` bank. Every read and store is bounded. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBaseDescriptorCopyCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerBaseDescriptorPrefix
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

/-- Name of the short bank for each of the six descriptor fields. -/
def DescriptorField.baseArrayName : DescriptorField → String
  | .tag0 => "base.tag0"
  | .tag1 => "base.tag1"
  | .arity => "base.arity"
  | .first => "base.first"
  | .second => "base.second"
  | .third => "base.third"

/-- This command is fixed for each of the six syntactic fields. -/
def copyBaseField (f : DescriptorField) : Com :=
  .store f.arrayName (.var "source.gate.i")
    (.get (DescriptorField.baseArrayName f) (.var "source.gate.i"))

/-- Exact short-bank data for an arbitrary descriptor field. -/
theorem baseFieldArray_eq
    {n G : ℕ} (base : PureCircuit n G)
    (σ : Env) (h : BaseDescriptorArrays base σ)
    (f : DescriptorField) :
    σ.arrs (DescriptorField.baseArrayName f) = f.table base := by
  have hfields :=
    (baseDescriptorArrays_iff base σ).mp h
  rcases hfields with
    ⟨h0, h1, ha, hu, hv, hw⟩
  cases f with
  | tag0 => simpa [DescriptorField.baseArrayName,
      DescriptorField.table, DescriptorField.value, tag0Table] using h0
  | tag1 => simpa [DescriptorField.baseArrayName,
      DescriptorField.table, DescriptorField.value, tag1Table] using h1
  | arity => simpa [DescriptorField.baseArrayName,
      DescriptorField.table, DescriptorField.value, arityTable] using ha
  | first => simpa [DescriptorField.baseArrayName,
      DescriptorField.table, DescriptorField.value, firstAddressTable] using hu
  | second => simpa [DescriptorField.baseArrayName,
      DescriptorField.table, DescriptorField.value, secondAddressTable] using hv
  | third => simpa [DescriptorField.baseArrayName,
      DescriptorField.table, DescriptorField.value, thirdAddressTable] using hw

/-- A source-column store leaves every short base bank untouched. -/
theorem baseDescriptorArrays_setSource
    {n G : ℕ} (base : PureCircuit n G)
    (σ : Env) (f : DescriptorField)
    (i v : ℕ)
    (h : BaseDescriptorArrays base σ) :
    BaseDescriptorArrays base
      (σ.setArr f.arrayName i v) := by
  have hp := (baseDescriptorArrays_iff base σ).mp h
  apply (baseDescriptorArrays_iff base _).mpr
  cases f <;>
    simpa [Env.setArr,
      DescriptorField.arrayName] using hp

/-- All six full descriptor array lengths survive a source-column
store, including the column that was just updated. -/
theorem sourceLengths_setSource
    (σ : Env) (f : DescriptorField)
    (i v L : ℕ)
    (h : ∀ g : DescriptorField,
      (σ.arrs g.arrayName).length = L) :
    ∀ g : DescriptorField,
      ((σ.setArr f.arrayName i v).arrs
        g.arrayName).length = L := by
  intro g
  by_cases hfg : g = f
  · subst g
    simpa [Env.setArr] using h f
  · have hname : g.arrayName ≠
        f.arrayName := by
      cases g <;> cases f <;>
        simp_all [DescriptorField.arrayName]
    simpa [Env.setArr, hname] using h g

private theorem tableIndex_lt {n G m : ℕ} (D : PureCircuit n G) (f : DescriptorField)
    (i : Fin m) (h : m ≤ G) : i.val < (f.table D).length := by
  rw [f.table_length]
  exact i.isLt.trans_le h

/-- One source-array cell is filled at cost four RAM operations. -/
theorem copyBaseField_run
    {inputs outputs boolGates baseWires baseGates B : ℕ}
    (base : PureCircuit baseWires baseGates)
    (Q : FairDivision.FE.BoolCircuit
      inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (f : DescriptorField)
    (i : Fin baseGates)
    (σ : Env)
    (hB : 3 < B)
    (hBaseGatesB : baseGates < B)
    (hFullWiresB :
      baseWires + boolGates * 9 < B)
    (hBase : BaseDescriptorArrays base σ)
    (hCursor : σ.vars "source.gate.i" = i.val)
    (hTargetLength :
      (σ.arrs f.arrayName).length =
        baseGates + boolGates * 9) :
    let D := boolBlockRawCircuit
      base Q input zero one
    Run B (copyBaseField f) σ
      (σ.setArr f.arrayName i.val
        ((f.table D)[i.val]'(tableIndex_lt D f i (by omega)))) 4 := by
  dsimp
  let D := boolBlockRawCircuit
    base Q input zero one
  have hi : i.val < (f.table D).length := tableIndex_lt D f i (by omega)
  have hBaseArray := baseFieldArray_eq base σ hBase f
  have hIndex :
      (Expr.var "source.gate.i").evalB B σ =
        some i.val := by
    simpa [hCursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.gate.i")
        (by simpa [hCursor] using
          i.isLt.trans hBaseGatesB))
  have hAt : (σ.arrs (DescriptorField.baseArrayName f))[i.val]? =
      some ((f.table D)[i.val]'hi) := by
    rw [hBaseArray, List.getElem?_eq_getElem (tableIndex_lt base f i le_rfl)]
    exact congrArg some (boolBlock_base_descriptor_at base Q input zero one f i).symm
  have hValB : (f.table D)[i.val]'hi < B := by
    let j := boolBlockGateCode baseGates boolGates (.inl i)
    have hj : j.val = i.val := baseGateCode_val baseGates boolGates i
    have hcell : (f.table D)[i.val]'hi = f.value (D.gate j) := by
      simpa only [hj] using f.table_at D j
    exact hcell.symm ▸ f.value_bound (D.gate j) B hB hFullWiresB
  have hValue : (Expr.get (DescriptorField.baseArrayName f) (.var "source.gate.i")).evalB B σ =
      some ((f.table D)[i.val]'hi) := evalB_get hIndex hAt hValB
  have hIndexLength :
      i.val < (σ.arrs f.arrayName).length := by
    rw [hTargetLength]
    omega
  simpa [copyBaseField, Expr.size] using
    (Run.store hIndex hValue hIndexLength)

/-- The same fixed store copies any shorter circuit whose six
fields agree with the prefix of a larger circuit. -/
theorem copyBaseField_run_general
    {oldWires oldGates newWires newGates B : ℕ}
    (old : PureCircuit oldWires oldGates)
    (D : PureCircuit newWires newGates)
    (hGateCount : oldGates ≤ newGates)
    (hPrefix : ∀ (f : DescriptorField) (i : Fin oldGates),
      (f.table D)[i.val]'(tableIndex_lt D f i hGateCount) =
        (f.table old)[i.val]'(tableIndex_lt old f i le_rfl))
    (f : DescriptorField)
    (i : Fin oldGates)
    (σ : Env)
    (hB : 3 < B)
    (hOldGatesB : oldGates < B)
    (hNewWiresB : newWires < B)
    (hBase : BaseDescriptorArrays old σ)
    (hCursor : σ.vars "source.gate.i" = i.val)
    (hTargetLength :
      (σ.arrs f.arrayName).length = newGates) :
    Run B (copyBaseField f) σ
      (σ.setArr f.arrayName i.val
        ((f.table D)[i.val]'(tableIndex_lt D f i hGateCount))) 4 := by
  have hi := tableIndex_lt D f i hGateCount
  have hBaseArray := baseFieldArray_eq old σ hBase f
  have hIndex :
      (Expr.var "source.gate.i").evalB B σ =
        some i.val := by
    simpa [hCursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.gate.i")
        (by simpa [hCursor] using
          i.isLt.trans hOldGatesB))
  have hiNew : i.val < newGates :=
    lt_of_lt_of_le i.isLt hGateCount
  have hAt : (σ.arrs (DescriptorField.baseArrayName f))[i.val]? =
      some ((f.table D)[i.val]'hi) := by
    rw [hBaseArray, List.getElem?_eq_getElem (tableIndex_lt old f i le_rfl)]
    exact congrArg some (hPrefix f i).symm
  have hValB : (f.table D)[i.val]'hi < B := by
    let j : Fin newGates := ⟨i.val, hiNew⟩
    have hcell : (f.table D)[i.val]'hi = f.value (D.gate j) := f.table_at D j
    exact hcell.symm ▸ f.value_bound (D.gate j) B hB hNewWiresB
  have hValue : (Expr.get (DescriptorField.baseArrayName f) (.var "source.gate.i")).evalB B σ =
      some ((f.table D)[i.val]'hi) := evalB_get hIndex hAt hValB
  have hIndexLength :
      i.val < (σ.arrs f.arrayName).length := by
    rw [hTargetLength]
    exact hiNew
  simpa [copyBaseField, Expr.size] using
    (Run.store hIndex hValue hIndexLength)

end StrongSpernerBaseDescriptorCopyCellRAM
end FairDivision.FE.Hardness
