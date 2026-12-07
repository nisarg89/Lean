import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerFreePurifyNumericDescriptors
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed address preparation for one PURIFY-chain record

The row base is the first new wire of one unary input. The stage's
leaf and continuation are consecutive, and a positive stage reads the
previous continuation. Stage zero reads its original root-cycle wire.
The command uses only RAM arithmetic and one fixed branch. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyStageAddressRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def preparePurifyStageAddresses : Com :=
  .seq
    (.assign "base.leaf"
      (.add (.var "base.row")
        (.mul (.lit 2) (.var "base.stage"))))
    (.seq
      (.assign "base.next"
        (.add (.var "base.leaf") (.lit 1)))
      (.ite (.lt (.var "base.stage") (.lit 1))
        (.assign "gate.u" (.var "base.root"))
        (.assign "gate.u"
          (.sub (.var "base.leaf") (.lit 1)))))

/-- Both output ports and the input port of a chain gate are computed
from scalar row, root, and stage registers. -/
theorem preparePurifyStageAddresses_spec
    (B row root stage : ℕ)
    (hrow : row < B) (hroot : root < B)
    (hstage : stage < B)
    (htwo : 2 < B)
    (hdouble : 2 * stage < B)
    (hleaf : row + 2 * stage < B)
    (hnext : row + 2 * stage + 1 < B)
    (hpositive : 0 < stage →
      row + 2 * stage - 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "base.row" = row ∧
        σ.vars "base.root" = root ∧
        σ.vars "base.stage" = stage)
      preparePurifyStageAddresses
      (fun σ τ =>
        τ.vars "base.leaf" = row + 2 * stage ∧
        τ.vars "base.next" = row + 2 * stage + 1 ∧
        τ.vars "gate.u" =
          (if stage = 0 then root
          else row + 2 * stage - 1) ∧
        τ.vars "base.row" = row ∧
        τ.vars "base.root" = root ∧
        τ.vars "base.stage" = stage ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      25 := by
  intro σ ⟨hrowσ, hrootσ, hstageσ⟩
  have erow : (Expr.var "base.row").evalB B σ =
      some row := by
    simpa [hrowσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "base.row")
        (by simpa [hrowσ] using hrow))
  have estage : (Expr.var "base.stage").evalB B σ =
      some stage := by
    simpa [hstageσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "base.stage")
        (by simpa [hstageσ] using hstage))
  have etwo : (Expr.lit 2).evalB B σ =
      some 2 := evalB_lit htwo
  have edouble :
      (Expr.mul (.lit 2) (.var "base.stage")).evalB B σ =
        some (2 * stage) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) etwo estage
        (by simpa only [hstageσ, Bop.apply_mul]
          using hdouble))
  have eleaf :
      (Expr.add (.var "base.row")
        (.mul (.lit 2) (.var "base.stage"))).evalB B σ =
        some (row + 2 * stage) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) erow edouble
        (by simpa only [hrowσ, hstageσ,
          Bop.apply_add, Bop.apply_mul]
          using hleaf))
  let υ := σ.setVar "base.leaf" (row + 2 * stage)
  have hrLeaf : Run B
      (.assign "base.leaf"
        (.add (.var "base.row")
          (.mul (.lit 2) (.var "base.stage"))))
      σ υ 6 := by
    simpa [υ, Expr.size] using Run.assign eleaf
  have hleafυ : υ.vars "base.leaf" =
      row + 2 * stage := by simp [υ]
  have eul : (Expr.var "base.leaf").evalB B υ =
      some (row + 2 * stage) := by
    simpa [hleafυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "base.leaf")
        (by simpa [hleafυ] using hleaf))
  have eone : (Expr.lit 1).evalB B υ =
      some 1 := evalB_lit (by omega)
  have enext :
      (Expr.add (.var "base.leaf") (.lit 1)).evalB B υ =
        some (row + 2 * stage + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eul eone
        (by simpa only [hleafυ, Bop.apply_add]
          using hnext))
  let θ := υ.setVar "base.next"
    (row + 2 * stage + 1)
  have hrNext : Run B
      (.assign "base.next"
        (.add (.var "base.leaf") (.lit 1)))
      υ θ 4 := by
    simpa [θ, Expr.size] using Run.assign enext
  have hstageθ : θ.vars "base.stage" = stage := by
    simpa [θ, υ] using hstageσ
  have hrootθ : θ.vars "base.root" = root := by
    simpa [θ, υ] using hrootσ
  have hleafθ : θ.vars "base.leaf" =
      row + 2 * stage := by simp [θ, υ]
  have estageθ : (Expr.var "base.stage").evalB B θ =
      some stage := by
    simpa [hstageθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "base.stage")
        (by simpa [hstageθ] using hstage))
  have eoneθ : (Expr.lit 1).evalB B θ =
      some 1 := evalB_lit (by omega)
  have econd :
      (Cond.lt (.var "base.stage") (.lit 1)).evalB B θ =
        some (decide (stage < 1)) := by
    simpa [hstageθ] using
      evalB_condLt estageθ eoneθ
  by_cases hz : stage = 0
  · have eRoot : (Expr.var "base.root").evalB B θ =
        some root := by
      simpa [hrootθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "base.root")
          (by simpa [hrootθ] using hroot))
    let τ := θ.setVar "gate.u" root
    have hrAssign : Run B
        (.assign "gate.u" (.var "base.root"))
        θ τ 2 := by
      simpa [τ, Expr.size] using Run.assign eRoot
    have hrBranch : Run B
        (.ite (.lt (.var "base.stage") (.lit 1))
          (.assign "gate.u" (.var "base.root"))
          (.assign "gate.u"
            (.sub (.var "base.leaf") (.lit 1))))
        θ τ 8 := by
      exact (Run.ite_true
        (by simpa [hz] using econd)
        hrAssign).mono (by simp [Cond.size, Expr.size] <;> omega)
    refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [preparePurifyStageAddresses] using
        (hrLeaf.seq (hrNext.seq hrBranch)).mono
          (by omega)
    all_goals simp [τ, θ, υ, hz, hrowσ,
      hrootσ, hstageσ]
  · have eLeaf : (Expr.var "base.leaf").evalB B θ =
        some (row + 2 * stage) := by
      simpa [hleafθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "base.leaf")
          (by simpa [hleafθ] using hleaf))
    have eSub :
        (Expr.sub (.var "base.leaf") (.lit 1)).evalB B θ =
          some (row + 2 * stage - 1) := by
      simpa only [Bop.apply_sub] using
        (evalB_bin (op := .sub) eLeaf eoneθ
          (by simpa only [hleafθ, Bop.apply_sub]
            using hpositive (Nat.pos_of_ne_zero hz)))
    let τ := θ.setVar "gate.u"
      (row + 2 * stage - 1)
    have hrAssign : Run B
        (.assign "gate.u"
          (.sub (.var "base.leaf") (.lit 1)))
        θ τ 4 := by
      simpa [τ, Expr.size] using Run.assign eSub
    have hrBranch : Run B
        (.ite (.lt (.var "base.stage") (.lit 1))
          (.assign "gate.u" (.var "base.root"))
          (.assign "gate.u"
            (.sub (.var "base.leaf") (.lit 1))))
        θ τ 8 := by
      exact (Run.ite_false
        (by simpa [hz] using econd)
        hrAssign).mono (by simp [Cond.size, Expr.size] <;> omega)
    refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [preparePurifyStageAddresses] using
        (hrLeaf.seq (hrNext.seq hrBranch)).mono
          (by omega)
    all_goals simp [τ, θ, υ, hz, hrowσ,
      hrootσ, hstageσ]

end StrongSpernerPurifyStageAddressRAM
end FairDivision.FE.Hardness
