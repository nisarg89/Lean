import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterScheduleWords
import Lax808846Proofs.Reasoning
import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Physical comparator-schedule and current-wire reads

The two fixed array reads identify the comparator's low/high positions.
The next two reads fetch the current wire references at those positions.
The RAM command is independent of the schedule and circuit size.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterStepLoadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterScheduleWords

/-- The fixed bitonic list in two read-only numeric arrays. -/
def ScheduleArrays (K : ℕ) (σ : Env) : Prop :=
  σ.arrs "sorter.schedule.low" = lowWords K ∧
  σ.arrs "sorter.schedule.high" = highWords K

/-- The live wire references in one mutable K-cell array. -/
def WireMapArray {K wires : ℕ}
    (before : Fin K → Fin wires) (σ : Env) : Prop :=
  σ.arrs "sorter.wireMap" = wireWords before

def loadSorterStep : Com :=
  .seq
    (.assign "sorter.low"
      (.get "sorter.schedule.low"
        (.var "sorter.step")))
    (.assign "sorter.high"
      (.get "sorter.schedule.high"
        (.var "sorter.step")))

private theorem evalScheduleCell
    (K B : ℕ)
    (step : Fin (paperSorterSteps K))
    (σ : Env) (a : String)
    (f : Fin (paperSorterSteps K) → ℕ)
    (hstepsB : paperSorterSteps K < B)
    (harr : σ.arrs a = List.ofFn f)
    (hcursor : σ.vars "sorter.step" = step.val)
    (hvalue : f step < B) :
    (Expr.get a (.var "sorter.step")).evalB B σ = some (f step) := by
  have hindex : (Expr.var "sorter.step").evalB B σ = some step.val := by
    simpa [hcursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "sorter.step")
        (by simpa [hcursor] using
          step.isLt.trans hstepsB))
  have hcell : (σ.arrs a)[step.val]? =
      some (f step) := by
    rw [harr]
    simp [List.getElem?_ofFn, step.isLt]
  exact evalB_get hindex hcell hvalue

/-- The schedule loader returns exactly the manuscript comparator at
this step, with both read-only arrays and tapes preserved. -/
theorem loadSorterStep_spec
    (K B : ℕ)
    (step : Fin (paperSorterSteps K))
    (hK : K < B)
    (hsteps : paperSorterSteps K < B) :
    Spec B
      (fun σ =>
        ScheduleArrays K σ ∧
        σ.vars "sorter.step" = step.val)
      loadSorterStep
      (fun σ τ =>
        τ.vars "sorter.low" =
          (stepAt K step).low.val ∧
        τ.vars "sorter.high" =
          (stepAt K step).high.val ∧
        τ.vars "sorter.step" = step.val ∧
        ScheduleArrays K τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      6 := by
  intro σ ⟨⟨hlow, hhigh⟩,
    hstep⟩
  let g := stepAt K step
  have hlowB : g.low.val < B :=
    g.low.isLt.trans hK
  have hhighB : g.high.val < B :=
    g.high.isLt.trans hK
  have eLow :
      (Expr.get "sorter.schedule.low"
        (.var "sorter.step")).evalB B σ =
          some g.low.val := by
    exact evalScheduleCell K B step σ
      "sorter.schedule.low"
      (fun s => (stepAt K s).low.val)
      hsteps hlow hstep hlowB
  let υ := σ.setVar "sorter.low" g.low.val
  have rLow : Run B
      (.assign "sorter.low"
        (.get "sorter.schedule.low"
          (.var "sorter.step"))) σ υ 3 := by
    simpa [υ, Expr.size] using
      Run.assign eLow
  have eHigh :
      (Expr.get "sorter.schedule.high"
        (.var "sorter.step")).evalB B υ =
          some g.high.val := by
    exact evalScheduleCell K B step υ
      "sorter.schedule.high"
      (fun s => (stepAt K s).high.val)
      hsteps (by simpa [υ, highWords] using hhigh)
      (by simpa [υ] using hstep)
      hhighB
  let τ := υ.setVar "sorter.high" g.high.val
  have rHigh : Run B
      (.assign "sorter.high"
        (.get "sorter.schedule.high"
          (.var "sorter.step"))) υ τ 3 := by
    simpa [τ, Expr.size] using
      Run.assign eHigh
  exact ⟨τ,
    by simpa [loadSorterStep] using
      rLow.seq rHigh,
    by simp [τ, υ, g],
    by simp [τ, υ, g],
    by simpa [τ, υ] using hstep,
    by simpa [ScheduleArrays, τ, υ]
      using (show ScheduleArrays K σ from
        ⟨hlow, hhigh⟩),
    rfl, rfl⟩

/-- Two subsequent indexed reads fetch the current wire references. -/
def loadSorterCurrentWires : Com :=
  .seq
    (.assign "sorter.left"
      (.get "sorter.wireMap"
        (.var "sorter.low")))
    (.assign "sorter.right"
      (.get "sorter.wireMap"
        (.var "sorter.high")))

private theorem evalWireCell
    {K wires B : ℕ}
    (before : Fin K → Fin wires)
    (i : Fin K) (σ : Env)
    (hK : K < B) (hwires : wires < B)
    (harr : WireMapArray before σ)
    (hindex : σ.vars "sorter.index" = i.val) :
    (Expr.get "sorter.wireMap"
      (.var "sorter.index")).evalB B σ =
        some (before i).val := by
  have eidx : (Expr.var "sorter.index").evalB B σ = some i.val := by
    simpa [hindex] using
      (evalB_var (B := B) (σ := σ)
        (x := "sorter.index")
        (by simpa [hindex] using
          i.isLt.trans hK))
  have ecell : (σ.arrs "sorter.wireMap")[i.val]? =
      some (before i).val := by
    rw [harr]
    simp [List.getElem?_ofFn, i.isLt, wireWords]
  exact evalB_get eidx ecell
    ((before i).isLt.trans hwires)

/-- The live-wire loader agrees with the symbolic comparator state. -/
theorem loadSorterCurrentWires_spec
    {K wires B : ℕ}
    (before : Fin K → Fin wires)
    (g : ComparatorStep K)
    (hK : K < B) (hwires : wires < B) :
    Spec B
      (fun σ =>
        WireMapArray before σ ∧
        σ.vars "sorter.low" = g.low.val ∧
        σ.vars "sorter.high" = g.high.val)
      loadSorterCurrentWires
      (fun σ τ =>
        τ.vars "sorter.left" =
          (before g.low).val ∧
        τ.vars "sorter.right" =
          (before g.high).val ∧
        τ.vars "sorter.low" = g.low.val ∧
        τ.vars "sorter.high" = g.high.val ∧
        WireMapArray before τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      6 := by
  intro σ ⟨hmap, hlow, hhigh⟩
  have eLow :
      (Expr.get "sorter.wireMap"
        (.var "sorter.low")).evalB B σ =
          some (before g.low).val := by
    have eidx : (Expr.var "sorter.low").evalB B σ = some g.low.val := by
      simpa [hlow] using
        (evalB_var (B := B) (σ := σ)
          (x := "sorter.low")
          (by simpa [hlow] using
            g.low.isLt.trans hK))
    have ecell :
        (σ.arrs "sorter.wireMap")[g.low.val]? =
          some (before g.low).val := by
      rw [hmap]
      simp [wireWords, g.low.isLt]
    exact evalB_get eidx ecell
      ((before g.low).isLt.trans hwires)
  let υ := σ.setVar "sorter.left"
    (before g.low).val
  have rLow : Run B
      (.assign "sorter.left"
        (.get "sorter.wireMap"
          (.var "sorter.low"))) σ υ 3 := by
    simpa [υ, Expr.size] using
      Run.assign eLow
  have eHigh :
      (Expr.get "sorter.wireMap"
        (.var "sorter.high")).evalB B υ =
          some (before g.high).val := by
    have eidx : (Expr.var "sorter.high").evalB B υ = some g.high.val := by
      simpa [υ, hhigh] using
        (evalB_var (B := B) (σ := υ)
          (x := "sorter.high")
          (by simpa [υ, hhigh] using
            g.high.isLt.trans hK))
    have ecell :
        (υ.arrs "sorter.wireMap")[g.high.val]? =
          some (before g.high).val := by
      have hmapυ : WireMapArray before υ := by
        simpa [WireMapArray, υ] using hmap
      rw [hmapυ]
      simp [wireWords, g.high.isLt]
    exact evalB_get eidx ecell
      ((before g.high).isLt.trans hwires)
  let τ := υ.setVar "sorter.right"
    (before g.high).val
  have rHigh : Run B
      (.assign "sorter.right"
        (.get "sorter.wireMap"
          (.var "sorter.high"))) υ τ 3 := by
    simpa [τ, Expr.size] using
      Run.assign eHigh
  exact ⟨τ,
    by simpa [loadSorterCurrentWires]
      using rLow.seq rHigh,
    by simp [τ, υ],
    by simp [τ, υ],
    by simpa [τ, υ] using hlow,
    by simpa [τ, υ] using hhigh,
    by simpa [WireMapArray, τ, υ]
      using hmap,
    rfl, rfl⟩

end StrongSpernerSorterStepLoadRAM
end FairDivision.FE.Hardness
