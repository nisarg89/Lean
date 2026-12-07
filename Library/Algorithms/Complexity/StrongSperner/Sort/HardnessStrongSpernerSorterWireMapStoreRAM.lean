import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterStepLoadRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterWireMapUpdate
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Physical two-store comparator wire-map transition

After writing five comparator gate records, the source producer updates
the two current wire references.  This fixed command stores fresh
outputs two and four into the comparator's low and high positions.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterWireMapStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterStepLoadRAM
open StrongSpernerSorterWireMapUpdate

/-- The same two array stores are used for every comparator. -/
def storeSorterWireMap : Com :=
  .seq
    (.store "sorter.wireMap"
      (.var "sorter.low")
      (.var "sorter.fresh2"))
    (.store "sorter.wireMap"
      (.var "sorter.high")
      (.var "sorter.fresh4"))

private theorem evalRegister
    {B : ℕ} (σ : Env)
    (x : String) (v : ℕ)
    (hB : v < B)
    (hreg : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hreg] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hreg] using hB))

/-- The pair of bounded stores exactly realizes the symbolic
`comparatorWireUpdate` and preserves the input and output tapes. -/
theorem storeSorterWireMap_spec
    {K wires B : ℕ}
    (before : Fin K → Fin wires)
    (g : ComparatorStep K)
    (out : Fin 5 → Fin wires)
    (hK : K < B) (hwires : wires < B) :
    Spec B
      (fun σ =>
        WireMapArray before σ ∧
        σ.vars "sorter.low" = g.low.val ∧
        σ.vars "sorter.high" = g.high.val ∧
        σ.vars "sorter.fresh2" = (out 2).val ∧
        σ.vars "sorter.fresh4" = (out 4).val)
      storeSorterWireMap
      (fun σ τ =>
        WireMapArray
          (comparatorWireUpdate g before out) τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      6 := by
  intro σ ⟨hmap, hlow,
    hhigh, hfresh2, hfresh4⟩
  change σ.arrs "sorter.wireMap" = wireWords before at hmap
  have eLow := evalRegister σ "sorter.low"
    g.low.val (g.low.isLt.trans hK) hlow
  have eValue2 := evalRegister σ "sorter.fresh2"
    (out 2).val ((out 2).isLt.trans hwires)
    hfresh2
  have hcapLow : g.low.val <
      (σ.arrs "sorter.wireMap").length := by
    rw [hmap, wireWords_length]
    exact g.low.isLt
  let υ := σ.setArr "sorter.wireMap"
    g.low.val (out 2).val
  have rLow : Run B
      (.store "sorter.wireMap"
        (.var "sorter.low")
        (.var "sorter.fresh2")) σ υ 3 := by
    simpa [υ, Expr.size] using
      Run.store eLow eValue2 hcapLow
  have eHigh := evalRegister υ "sorter.high"
    g.high.val (g.high.isLt.trans hK)
    (by simpa [υ] using hhigh)
  have eValue4 := evalRegister υ "sorter.fresh4"
    (out 4).val ((out 4).isLt.trans hwires)
    (by simpa [υ] using hfresh4)
  have hcapHigh : g.high.val <
      (υ.arrs "sorter.wireMap").length := by
    simpa [υ, Env.setArr, hmap,
      wireWords_length] using g.high.isLt
  let τ := υ.setArr "sorter.wireMap"
    g.high.val (out 4).val
  have rHigh : Run B
      (.store "sorter.wireMap"
        (.var "sorter.high")
        (.var "sorter.fresh4")) υ τ 3 := by
    simpa [τ, Expr.size] using
      Run.store eHigh eValue4 hcapHigh
  have hfinal : WireMapArray
      (comparatorWireUpdate g before out)
        τ := by
    change τ.arrs "sorter.wireMap" =
      wireWords (comparatorWireUpdate g before out)
    rw [← updatedWireWords_eq]
    simp [τ, υ, Env.setArr,
      updatedWireWords, hmap]
  exact ⟨τ,
    by simpa [storeSorterWireMap]
      using rLow.seq rHigh,
    hfinal, rfl, rfl⟩

end StrongSpernerSorterWireMapStoreRAM
end FairDivision.FE.Hardness
