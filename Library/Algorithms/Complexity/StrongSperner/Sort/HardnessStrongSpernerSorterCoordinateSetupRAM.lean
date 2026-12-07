import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterInputTableRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterCoordinateRAM
import Mathlib.Tactic

/-!
# Fixed arithmetic setup for one paper sorter coordinate

The source producer computes this coordinate's corrected-label output
gate and the first five-wire comparator block. The other constants
are initialized once for the full reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterCoordinateSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterInputWireNumeric

/-- Two fixed bounded assignments, independent of dimension. -/
def prepareSorterCoordinate : Com :=
  .seq
    (.assign "sorter.correctedOutputGate"
      (.add
        (.add (.var "sorter.rawGateBase")
          (.mul (.lit 4)
            (.var "sorter.coordinate")))
        (.lit 3)))
    (.assign "sorter.coordinateBase"
      (.add (.var "sorter.oldWires")
        (.mul (.var "sorter.fiveSteps")
          (.var "sorter.coordinate"))))

theorem prepareSorterCoordinate_spec
    (N M gates K oldWires coordinate B : ℕ)
    (hB : 9 < B)
    (hcoordB : coordinate < B)
    (hrawB : N * unaryDecoderGates M +
      gates < B)
    (hfourB : 4 * coordinate < B)
    (houtputB :
      correctedOutputAddress N M gates
        coordinate < B)
    (hOldB : oldWires < B)
    (hfiveB : 5 * paperSorterSteps K < B)
    (hproductB :
      (5 * paperSorterSteps K) *
        coordinate < B)
    (hbaseB : oldWires +
      (5 * paperSorterSteps K) *
        coordinate < B) :
    Spec B
      (fun σ =>
        σ.vars "sorter.coordinate" =
          coordinate ∧
        σ.vars "sorter.rawGateBase" =
          N * unaryDecoderGates M + gates ∧
        σ.vars "sorter.oldWires" =
          oldWires ∧
        σ.vars "sorter.fiveSteps" =
          5 * paperSorterSteps K)
      prepareSorterCoordinate
      (fun σ τ =>
        τ.vars "sorter.correctedOutputGate" =
          correctedOutputAddress N M gates
            coordinate ∧
        τ.vars "sorter.coordinateBase" =
          oldWires +
            5 * paperSorterSteps K *
              coordinate ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      14 := by
  intro σ ⟨hcoordσ, hrawσ,
    hOldσ, hFiveσ⟩
  have eCoordinate :
      (Expr.var "sorter.coordinate").evalB B σ = some coordinate := by
    simpa only [hcoordσ] using
      (evalB_var (B := B) (σ := σ) (x := "sorter.coordinate")
        (by simpa only [hcoordσ] using hcoordB))
  have eRaw : (Expr.var "sorter.rawGateBase").evalB B σ =
      some (N * unaryDecoderGates M + gates) := by
    simpa only [hrawσ] using
      (evalB_var (B := B) (σ := σ) (x := "sorter.rawGateBase")
        (by simpa only [hrawσ] using hrawB))
  have eFour :
      (Expr.mul (.lit 4) (.var "sorter.coordinate")).evalB B σ =
        some (4 * coordinate) :=
    evalB_bin (op := .mul) (evalB_lit (by omega : 4 < B))
      eCoordinate hfourB
  have ePartial :
      (Expr.add (.var "sorter.rawGateBase")
        (.mul (.lit 4) (.var "sorter.coordinate"))).evalB B σ =
          some (N * unaryDecoderGates M + gates + 4 * coordinate) :=
    evalB_bin (op := .add) eRaw eFour (by
      change N * unaryDecoderGates M + gates + 4 * coordinate < B
      dsimp [correctedOutputAddress] at houtputB
      omega)
  have eOutput :
      (Expr.add
        (.add (.var "sorter.rawGateBase")
          (.mul (.lit 4) (.var "sorter.coordinate")))
        (.lit 3)).evalB B σ =
          some (correctedOutputAddress N M gates coordinate) :=
    evalB_bin (op := .add) ePartial (evalB_lit (by omega : 3 < B)) houtputB
  let υ := σ.setVar
    "sorter.correctedOutputGate"
    (correctedOutputAddress N M gates
      coordinate)
  have rOutput : Run B
      (.assign "sorter.correctedOutputGate"
        (.add
          (.add (.var "sorter.rawGateBase")
            (.mul (.lit 4)
              (.var "sorter.coordinate")))
          (.lit 3))) σ υ 8 := by
    simpa [υ, Expr.size] using
      Run.assign eOutput
  have eFive : (Expr.var "sorter.fiveSteps").evalB B υ =
      some (5 * paperSorterSteps K) := by
    have hFive : υ.vars "sorter.fiveSteps" = 5 * paperSorterSteps K := by
      simpa [υ, Env.setVar] using hFiveσ
    simpa only [hFive] using
      (evalB_var (B := B) (σ := υ) (x := "sorter.fiveSteps")
        (by simpa only [hFive] using hfiveB))
  have eCoordinateAfter : (Expr.var "sorter.coordinate").evalB B υ =
      some coordinate := by
    have hCoordinate : υ.vars "sorter.coordinate" = coordinate := by
      simpa [υ, Env.setVar] using hcoordσ
    simpa only [hCoordinate] using
      (evalB_var (B := B) (σ := υ) (x := "sorter.coordinate")
        (by simpa only [hCoordinate] using hcoordB))
  have eOld : (Expr.var "sorter.oldWires").evalB B υ =
      some oldWires := by
    have hOld : υ.vars "sorter.oldWires" = oldWires := by
      simpa [υ, Env.setVar] using hOldσ
    simpa only [hOld] using
      (evalB_var (B := B) (σ := υ) (x := "sorter.oldWires")
        (by simpa only [hOld] using hOldB))
  have eProduct :
      (Expr.mul (.var "sorter.fiveSteps") (.var "sorter.coordinate")).evalB B υ =
        some (5 * paperSorterSteps K * coordinate) :=
    evalB_bin (op := .mul) eFive eCoordinateAfter hproductB
  have eBase :
      (Expr.add (.var "sorter.oldWires")
        (.mul (.var "sorter.fiveSteps") (.var "sorter.coordinate"))).evalB B υ =
          some (oldWires + 5 * paperSorterSteps K * coordinate) :=
    evalB_bin (op := .add) eOld eProduct hbaseB
  let τ := υ.setVar "sorter.coordinateBase"
    (oldWires +
      (5 * paperSorterSteps K) * coordinate)
  have rBase : Run B
      (.assign "sorter.coordinateBase"
        (.add (.var "sorter.oldWires")
          (.mul (.var "sorter.fiveSteps")
            (.var "sorter.coordinate"))))
      υ τ 6 := by
    simpa [τ, Expr.size] using
      Run.assign eBase
  exact ⟨τ,
    by simpa [prepareSorterCoordinate]
      using rOutput.seq rBase,
    by simp [τ, υ],
    by simp [τ, υ,
      Nat.mul_assoc],
    rfl, rfl, rfl⟩

end StrongSpernerSorterCoordinateSetupRAM
end FairDivision.FE.Hardness
