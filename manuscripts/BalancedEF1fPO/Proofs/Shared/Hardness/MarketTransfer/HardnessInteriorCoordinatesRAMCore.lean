import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# The original interior-coordinate program with runtime block length

The command, cost18 and numeric proof are unchanged. The historical named
facade supplies 2T-1; the current facade supplies T-1.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedInterpolationCoordinatesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Decode the source agent and interpolation index from an expanded
row, then decode the source good from its original copy block. -/
def decodeCoordinates : Com :=
  .seq (.assign "copy.off"
      (.sub (.var "copy.row") (.var "copy.twice")))
    (.seq (.assign "copy.srcRow"
        (.div (.var "copy.off") (.var "copy.interpLen")))
      (.seq (.assign "copy.t"
          (.sub (.var "copy.off")
            (.mul (.var "copy.srcRow")
              (.var "copy.interpLen"))))
        (.assign "copy.srcGood"
          (.div (.var "copy.good") (.var "copy.k")))))

theorem decodeCoordinates_spec
    (B row good twice interpLen k : ℕ)
    (hrowB : row < B) (hgoodB : good < B)
    (htwiceB : twice < B)
    (hinterpLenB : interpLen < B)
    (hkB : k < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.row" = row ∧
        σ.vars "copy.good" = good ∧
        σ.vars "copy.twice" = twice ∧
        σ.vars "copy.interpLen" = interpLen ∧
        σ.vars "copy.k" = k)
      decodeCoordinates
      (fun σ τ =>
        τ.vars "copy.off" = row - twice ∧
        τ.vars "copy.srcRow" =
          (row - twice) / interpLen ∧
        τ.vars "copy.t" =
          (row - twice) % interpLen ∧
        τ.vars "copy.srcGood" = good / k ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      18 := by
  intro σ ⟨hrow, hgood, htwice, hlen, hk⟩
  let off := row - twice
  let src := off / interpLen
  let prod := src * interpLen
  have hoffB : off < B := by
    dsimp [off]
    omega
  have hsrcB : src < B :=
    lt_of_le_of_lt (Nat.div_le_self off interpLen) hoffB
  have hprodLe : prod ≤ off := by
    dsimp [prod, src]
    exact Nat.div_mul_le_self off interpLen
  have hprodB : prod < B := hprodLe.trans_lt hoffB
  have htB : off - prod < B := by omega
  have hgoodDivB : good / k < B :=
    lt_of_le_of_lt (Nat.div_le_self good k) hgoodB
  have hrem : off - prod = off % interpLen := by
    dsimp [prod, src]
    simpa only [Nat.mul_comm] using
      (Nat.mod_eq_sub_mul_div (x := off) (k := interpLen)).symm
  have hrowEval : (Expr.var "copy.row").evalB B σ =
      some row := by
    simpa only [hrow] using
      (evalB_var (B := B) (σ := σ) (x := "copy.row")
        (by simpa only [hrow] using hrowB))
  have htwiceEval : (Expr.var "copy.twice").evalB B σ =
      some twice := by
    simpa only [htwice] using
      (evalB_var (B := B) (σ := σ) (x := "copy.twice")
        (by simpa only [htwice] using htwiceB))
  have hoffEval :
      (Expr.sub (.var "copy.row")
        (.var "copy.twice")).evalB B σ =
          some off := by
    simpa only [Bop.apply_sub, off] using
      (evalB_bin (op := .sub) hrowEval htwiceEval hoffB)
  let υ := σ.setVar "copy.off" off
  have hrOff : Run B
      (.assign "copy.off"
        (.sub (.var "copy.row") (.var "copy.twice")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign hoffEval
  have hoffVar : (Expr.var "copy.off").evalB B υ =
      some off := by
    simpa [υ] using
      (evalB_var (B := B) (σ := υ) (x := "copy.off")
        (by simp [υ, hoffB]))
  have hlenVar : (Expr.var "copy.interpLen").evalB B υ =
      some interpLen := by
    simpa [υ, hlen] using
      (evalB_var (B := B) (σ := υ)
        (x := "copy.interpLen")
        (by simpa [υ, hlen] using hinterpLenB))
  have hsrcEval :
      (Expr.div (.var "copy.off")
        (.var "copy.interpLen")).evalB B υ =
          some src := by
    simpa only [Bop.apply_div, src] using
      (evalB_bin (op := .div) hoffVar hlenVar hsrcB)
  let θ := υ.setVar "copy.srcRow" src
  have hrSrc : Run B
      (.assign "copy.srcRow"
        (.div (.var "copy.off")
          (.var "copy.interpLen")))
      υ θ 4 := by
    simpa [θ, Expr.size] using Run.assign hsrcEval
  have hoffVarθ : (Expr.var "copy.off").evalB B θ =
      some off := by
    simpa [θ, υ] using
      (evalB_var (B := B) (σ := θ) (x := "copy.off")
        (by simp [θ, υ, hoffB]))
  have hsrcVarθ : (Expr.var "copy.srcRow").evalB B θ =
      some src := by
    simpa [θ] using
      (evalB_var (B := B) (σ := θ) (x := "copy.srcRow")
        (by simp [θ, hsrcB]))
  have hlenVarθ :
      (Expr.var "copy.interpLen").evalB B θ =
        some interpLen := by
    simpa [θ, υ, hlen] using
      (evalB_var (B := B) (σ := θ)
        (x := "copy.interpLen")
        (by simpa [θ, υ, hlen] using hinterpLenB))
  have hprodEval :
      (Expr.mul (.var "copy.srcRow")
        (.var "copy.interpLen")).evalB B θ =
          some prod := by
    simpa only [Bop.apply_mul, prod] using
      (evalB_bin (op := .mul) hsrcVarθ hlenVarθ hprodB)
  have htEval :
      (Expr.sub (.var "copy.off")
        (.mul (.var "copy.srcRow")
          (.var "copy.interpLen"))).evalB B θ =
          some (off - prod) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) hoffVarθ hprodEval htB)
  let κ := θ.setVar "copy.t" (off - prod)
  have hrT : Run B
      (.assign "copy.t"
        (.sub (.var "copy.off")
          (.mul (.var "copy.srcRow")
            (.var "copy.interpLen"))))
      θ κ 6 := by
    simpa [κ, Expr.size] using Run.assign htEval
  have hgoodVarκ : (Expr.var "copy.good").evalB B κ =
      some good := by
    simpa [κ, θ, υ, hgood] using
      (evalB_var (B := B) (σ := κ) (x := "copy.good")
        (by simpa [κ, θ, υ, hgood] using hgoodB))
  have hkVarκ : (Expr.var "copy.k").evalB B κ =
      some k := by
    simpa [κ, θ, υ, hk] using
      (evalB_var (B := B) (σ := κ) (x := "copy.k")
        (by simpa [κ, θ, υ, hk] using hkB))
  have hgoodDivEval :
      (Expr.div (.var "copy.good")
        (.var "copy.k")).evalB B κ =
          some (good / k) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hgoodVarκ hkVarκ hgoodDivB)
  let τ := κ.setVar "copy.srcGood" (good / k)
  have hrGood : Run B
      (.assign "copy.srcGood"
        (.div (.var "copy.good") (.var "copy.k")))
      κ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hgoodDivEval
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simpa [decodeCoordinates] using
      hrOff.seq (hrSrc.seq (hrT.seq hrGood))
  · simp [τ, κ, θ, υ, off]
  · simp [τ, κ, θ, υ, src, off]
  · simp [τ, κ, hrem, off]
  · simp [τ]

end FairDivision.FE.Hardness.ExpandedInterpolationCoordinatesRAM
