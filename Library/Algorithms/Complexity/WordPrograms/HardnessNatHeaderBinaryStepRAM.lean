import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBitStep
import Lax109476Proofs.RamArithmetic

/-!
# One costed low-bit step for the FE dimension header

The fixed IMP+ program divides the remaining dimension by two, computes its
low bit as `v - 2*(v/2)`, writes that bit, and keeps the quotient for the next
iteration. All intermediate words remain below the chosen RAM bound.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NatHeaderBinaryStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- One low-order binary digit and one halving step. -/
def emitBinaryStep : Com :=
  .seq (.assign "hdr.half" (.div (.var "hdr.v") (.lit 2)))
    (.seq (.assign "hdr.bit"
      (.sub (.var "hdr.v")
        (.mul (.lit 2) (.var "hdr.half"))))
      (.seq (.write (.var "hdr.bit"))
        (.assign "hdr.v" (.var "hdr.half"))))

/-- The four instructions emit exactly the next public binary digit. -/
theorem emitBinaryStep_spec (B v : ℕ)
    (hB : 2 < B) (hvB : v < B) :
    Spec B (fun σ => σ.vars "hdr.v" = v)
      emitBinaryStep
      (fun σ τ =>
        τ.vars "hdr.v" = v / 2 ∧
        τ.out = σ.out ++ [v - 2 * (v / 2)])
      14 := by
  intro σ hσ
  have hvarσ : (Expr.var "hdr.v").evalB B σ = some v := by
    have hσB : σ.vars "hdr.v" < B := by simpa [hσ] using hvB
    simpa only [hσ] using
      (evalB_var (B := B) (σ := σ) (x := "hdr.v") hσB)
  have htwoσ : (Expr.lit 2).evalB B σ = some 2 :=
    evalB_lit hB
  have hhalfB : v / 2 < B :=
    (Nat.div_le_self _ _).trans_lt hvB
  have hdiv : (Expr.div (.var "hdr.v") (.lit 2)).evalB B σ =
      some (v / 2) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op:=.div) hvarσ htwoσ
        (by simpa only [Bop.apply_div] using hhalfB))
  let υ := σ.setVar "hdr.half" (v / 2)
  have hrHalf : Run B
      (.assign "hdr.half" (.div (.var "hdr.v") (.lit 2)))
      σ υ 4 := by
    simpa [υ, Expr.size] using (Run.assign hdiv)
  have hυv : υ.vars "hdr.v" = v := by simp [υ, hσ]
  have hυhalf : υ.vars "hdr.half" = v / 2 := by simp [υ]
  have hprodLe : 2 * (v / 2) ≤ v := by
    have h := Nat.mod_add_div v 2
    omega
  have hprodB : 2 * (v / 2) < B := hprodLe.trans_lt hvB
  have hbitB : v - 2 * (v / 2) < B :=
    (Nat.sub_le _ _).trans_lt hvB
  have hvarυ : (Expr.var "hdr.v").evalB B υ = some v := by
    have hvυB : υ.vars "hdr.v" < B := by simpa [hυv] using hvB
    simpa only [hυv] using
      (evalB_var (B := B) (σ := υ) (x := "hdr.v") hvυB)
  have hhalfυ : (Expr.var "hdr.half").evalB B υ =
      some (v / 2) := by
    have hhυB : υ.vars "hdr.half" < B := by
      simpa [hυhalf] using hhalfB
    simpa only [hυhalf] using
      (evalB_var (B := B) (σ := υ) (x := "hdr.half") hhυB)
  have htwoυ : (Expr.lit 2).evalB B υ = some 2 :=
    evalB_lit hB
  have hprod :
      (Expr.mul (.lit 2) (.var "hdr.half")).evalB B υ =
        some (2 * (v / 2)) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op:=.mul) htwoυ hhalfυ
        (by simpa only [Bop.apply_mul] using hprodB))
  have hsub :
      (Expr.sub (.var "hdr.v")
        (.mul (.lit 2) (.var "hdr.half"))).evalB B υ =
        some (v - 2 * (v / 2)) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op:=.sub) hvarυ hprod
        (by simpa only [Bop.apply_sub] using hbitB))
  let θ := υ.setVar "hdr.bit" (v - 2 * (v / 2))
  have hrBit : Run B
      (.assign "hdr.bit"
        (.sub (.var "hdr.v")
          (.mul (.lit 2) (.var "hdr.half"))))
      υ θ 6 := by
    simpa [θ, Expr.size] using (Run.assign hsub)
  have hθbit : θ.vars "hdr.bit" = v - 2 * (v / 2) := by
    simp [θ]
  have hbitθ : (Expr.var "hdr.bit").evalB B θ =
      some (v - 2 * (v / 2)) := by
    have hbθB : θ.vars "hdr.bit" < B := by
      simpa [hθbit] using hbitB
    simpa only [hθbit] using
      (evalB_var (B := B) (σ := θ) (x := "hdr.bit") hbθB)
  let ω : Env := { θ with out := θ.out ++ [v - 2 * (v / 2)] }
  have hrWrite : Run B (.write (.var "hdr.bit")) θ ω 2 := by
    simpa [ω, Expr.size] using (Run.write hbitθ)
  have hωhalf : ω.vars "hdr.half" = v / 2 := by
    simp [ω, θ, υ]
  have hhalfω : (Expr.var "hdr.half").evalB B ω =
      some (v / 2) := by
    have hhωB : ω.vars "hdr.half" < B := by
      simpa [hωhalf] using hhalfB
    simpa only [hωhalf] using
      (evalB_var (B := B) (σ := ω) (x := "hdr.half") hhωB)
  let τ := ω.setVar "hdr.v" (v / 2)
  have hrNext : Run B (.assign "hdr.v" (.var "hdr.half"))
      ω τ 2 := by
    simpa [τ, Expr.size] using (Run.assign hhalfω)
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [emitBinaryStep] using
      (hrHalf.seq (hrBit.seq (hrWrite.seq hrNext)))
  · simp [τ]
  · simp [τ, ω, θ, υ]

end NatHeaderBinaryStepRAM
end FairDivision.FE.Hardness
