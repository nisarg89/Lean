import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterStepLoadRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterComparatorFieldsRAM
import Mathlib.Tactic

/-!
# Physical five-wire address calculator for a sorter comparator

A coordinate's comparator blocks occupy consecutive five-wire ranges.
The fixed command computes their current base and the other four fresh
wire addresses from the coordinate base and step counter.  No typed
circuit appears in the command.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterFreshWiresRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterComparatorFieldsRAM

/-- A comparator at `step` starts five words after the previous one. -/
def freshBase (coordinateBase step : ℕ) : ℕ :=
  coordinateBase + 5 * step

def prepareSorterFreshWires : Com :=
  .seq
    (.assign "sorter.fresh0"
      (.add (.var "sorter.coordinateBase")
        (.mul (.lit 5) (.var "sorter.step"))))
    (.seq
      (.assign "sorter.fresh1"
        (.add (.var "sorter.fresh0") (.lit 1)))
      (.seq
        (.assign "sorter.fresh2"
          (.add (.var "sorter.fresh1") (.lit 1)))
        (.seq
          (.assign "sorter.fresh3"
            (.add (.var "sorter.fresh2") (.lit 1)))
          (.assign "sorter.fresh4"
            (.add (.var "sorter.fresh3") (.lit 1))))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String)
    (v : ℕ) (hv : v < B)
    (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

private theorem evalNext
    {B : ℕ} (σ : Env) (x : String)
    (v : ℕ) (hv : v < B)
    (hvnext : v + 1 < B)
    (hx : σ.vars x = v) :
    (Expr.add (.var x) (.lit 1)).evalB B σ = some (v + 1) := by
  simpa only [Bop.apply_add] using
    (evalB_bin (op := .add) (evalVar σ x v hv hx)
      (evalB_lit (by omega : 1 < B))
      hvnext)

/-- Exact scalar addresses and a constant cost of twenty-two. -/
theorem prepareSorterFreshWires_spec
    (coordinateBase step B : ℕ)
    (hB : 5 < B)
    (hBase : freshBase coordinateBase step + 4 < B) :
    Spec B
      (fun σ =>
        σ.vars "sorter.coordinateBase" =
          coordinateBase ∧
        σ.vars "sorter.step" = step)
      prepareSorterFreshWires
      (fun σ τ =>
        τ.vars "sorter.fresh0" =
          freshBase coordinateBase step ∧
        τ.vars "sorter.fresh1" =
          freshBase coordinateBase step + 1 ∧
        τ.vars "sorter.fresh2" =
          freshBase coordinateBase step + 2 ∧
        τ.vars "sorter.fresh3" =
          freshBase coordinateBase step + 3 ∧
        τ.vars "sorter.fresh4" =
          freshBase coordinateBase step + 4 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      22 := by
  intro σ ⟨hcoordinate, hstep⟩
  have hcoordB : coordinateBase < B := by
    dsimp [freshBase] at hBase
    omega
  have hstepB : step < B := by
    dsimp [freshBase] at hBase
    omega
  have htimesB : 5 * step < B := by
    dsimp [freshBase] at hBase
    omega
  have eTimes :
      (Expr.mul (.lit 5) (.var "sorter.step")).evalB B σ = some (5 * step) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalB_lit (by omega : 5 < B))
        (evalVar σ "sorter.step" step
          hstepB hstep)
        htimesB)
  have eBase :
      (Expr.add (.var "sorter.coordinateBase")
        (.mul (.lit 5) (.var "sorter.step"))).evalB B σ =
          some (freshBase coordinateBase step) := by
    simpa only [Bop.apply_add,
      freshBase] using
      (evalB_bin (op := .add)
        (evalVar σ "sorter.coordinateBase"
          coordinateBase hcoordB hcoordinate)
        eTimes (by
          change coordinateBase + 5 * step < B
          dsimp only [freshBase] at hBase
          omega))
  let σ0 := σ.setVar "sorter.fresh0"
    (freshBase coordinateBase step)
  have r0 : Run B
      (.assign "sorter.fresh0"
        (.add (.var "sorter.coordinateBase")
          (.mul (.lit 5) (.var "sorter.step"))))
      σ σ0 6 := by
    simpa [σ0, Expr.size] using
      Run.assign eBase
  have e1 :
      (Expr.add (.var "sorter.fresh0")
        (.lit 1)).evalB B σ0 =
          some (freshBase coordinateBase step + 1) := by
    exact evalNext σ0 "sorter.fresh0"
      (freshBase coordinateBase step)
      (by omega) (by omega) rfl
  let σ1 := σ0.setVar "sorter.fresh1"
    (freshBase coordinateBase step + 1)
  have r1 : Run B
      (.assign "sorter.fresh1"
        (.add (.var "sorter.fresh0")
          (.lit 1))) σ0 σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign e1
  have e2 :
      (Expr.add (.var "sorter.fresh1")
        (.lit 1)).evalB B σ1 =
          some (freshBase coordinateBase step + 2) := by
    simpa [Nat.add_assoc] using
      (evalNext σ1 "sorter.fresh1"
        (freshBase coordinateBase step + 1)
        (by omega) (by omega) rfl)
  let σ2 := σ1.setVar "sorter.fresh2"
    (freshBase coordinateBase step + 2)
  have r2 : Run B
      (.assign "sorter.fresh2"
        (.add (.var "sorter.fresh1")
          (.lit 1))) σ1 σ2 4 := by
    simpa [σ2, Expr.size] using
      Run.assign e2
  have e3 :
      (Expr.add (.var "sorter.fresh2")
        (.lit 1)).evalB B σ2 =
          some (freshBase coordinateBase step + 3) := by
    simpa [Nat.add_assoc] using
      (evalNext σ2 "sorter.fresh2"
        (freshBase coordinateBase step + 2)
        (by omega) (by omega) rfl)
  let σ3 := σ2.setVar "sorter.fresh3"
    (freshBase coordinateBase step + 3)
  have r3 : Run B
      (.assign "sorter.fresh3"
        (.add (.var "sorter.fresh2")
          (.lit 1))) σ2 σ3 4 := by
    simpa [σ3, Expr.size] using
      Run.assign e3
  have e4 :
      (Expr.add (.var "sorter.fresh3")
        (.lit 1)).evalB B σ3 =
          some (freshBase coordinateBase step + 4) := by
    simpa [Nat.add_assoc] using
      (evalNext σ3 "sorter.fresh3"
        (freshBase coordinateBase step + 3)
        (by omega) hBase rfl)
  let τ := σ3.setVar "sorter.fresh4"
    (freshBase coordinateBase step + 4)
  have r4 : Run B
      (.assign "sorter.fresh4"
        (.add (.var "sorter.fresh3")
          (.lit 1))) σ3 τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign e4
  exact ⟨τ,
    by simpa [prepareSorterFreshWires]
      using r0.seq (r1.seq
        (r2.seq (r3.seq r4))),
    by simp [τ, σ3, σ2, σ1, σ0],
    by simp [τ, σ3, σ2, σ1, σ0],
    by simp [τ, σ3, σ2, σ1, σ0],
    by simp [τ, σ3, σ2, σ1, σ0],
    by simp [τ, σ3, σ2, σ1, σ0],
    by simp [τ, σ3, σ2, σ1, σ0],
    rfl, rfl⟩

end StrongSpernerSorterFreshWiresRAM
end FairDivision.FE.Hardness
