import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapTableRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed scalar setup for the copied unary input-wire map

The source header supplies `N`, `M`, and the chosen positive PURIFY
length `q`. Six fixed arithmetic assignments prepare all counters,
row widths, and the final high port needed by the nested map writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputMapSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def setupPurifyInputMap : Com :=
  .seq
    (.assign "copy.input.count"
      (.mul (.var "source.N") (.var "source.M")))
    (.seq
      (.assign "copy.q" (.var "purify.q"))
      (.seq
        (.assign "copy.rootBase"
          (.add (.lit 12)
            (.mul (.lit 2)
              (.var "copy.input.count"))))
        (.seq
          (.assign "copy.pairWidth"
            (.mul (.lit 2) (.var "copy.q")))
          (.seq
            (.assign "copy.lastPort"
              (.sub
                (.mul (.lit 2) (.var "copy.q"))
                (.lit 1)))
            (.assign "copy.copy.count"
              (.add (.var "copy.q") (.lit 1)))))))

theorem setupPurifyInputMap_spec
    (B N M q : ℕ)
    (hq : 0 < q)
    (hB : 12 < B)
    (hN : N < B) (hM : M < B)
    (hqB : q < B)
    (hNM : N * M < B)
    (hDoubleNM : 2 * (N * M) < B)
    (hRoot : 12 + 2 * (N * M) < B)
    (hDoubleQ : 2 * q < B)
    (hLast : 2 * (q - 1) + 1 < B)
    (hQ1 : q + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "source.M" = M ∧
        σ.vars "purify.q" = q)
      setupPurifyInputMap
      (fun σ τ =>
        τ.vars "copy.input.count" = N * M ∧
        τ.vars "copy.q" = q ∧
        τ.vars "copy.rootBase" =
          12 + 2 * (N * M) ∧
        τ.vars "copy.pairWidth" = 2 * q ∧
        τ.vars "copy.lastPort" =
          2 * (q - 1) + 1 ∧
        τ.vars "copy.copy.count" = q + 1 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      26 := by
  intro σ ⟨hNσ, hMσ, hqσ⟩
  have eN : (Expr.var "source.N").evalB B σ =
      some N := by
    simpa [hNσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.N")
        (by simpa [hNσ] using hN))
  have eM : (Expr.var "source.M").evalB B σ =
      some M := by
    simpa [hMσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.M")
        (by simpa [hMσ] using hM))
  have eNM :
      (Expr.mul (.var "source.N")
        (.var "source.M")).evalB B σ =
          some (N * M) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) eN eM
        (by simpa only [hNσ, hMσ,
            Bop.apply_mul] using hNM))
  let σ1 := σ.setVar "copy.input.count" (N * M)
  have r1 : Run B
      (.assign "copy.input.count"
        (.mul (.var "source.N")
          (.var "source.M"))) σ σ1 4 := by
    simpa [σ1, Expr.size] using Run.assign eNM
  have hq1 : σ1.vars "purify.q" = q := by
    simpa [σ1] using hqσ
  have eq : (Expr.var "purify.q").evalB B σ1 =
      some q := by
    simpa [hq1] using
      (evalB_var (B := B) (σ := σ1)
        (x := "purify.q")
        (by simpa [hq1] using hqB))
  let σ2 := σ1.setVar "copy.q" q
  have r2 : Run B
      (.assign "copy.q" (.var "purify.q"))
        σ1 σ2 2 := by
    simpa [σ2, Expr.size] using Run.assign eq
  have e12 : (Expr.lit 12).evalB B σ2 =
      some 12 := evalB_lit (by omega)
  have e2 : (Expr.lit 2).evalB B σ2 =
      some 2 := evalB_lit (by omega)
  have hNM2 : σ2.vars "copy.input.count" =
      N * M := by simp [σ2, σ1]
  have ecount :
      (Expr.var "copy.input.count").evalB B σ2 =
        some (N * M) := by
    simpa [hNM2] using
      (evalB_var (B := B) (σ := σ2)
        (x := "copy.input.count")
        (by simpa [hNM2] using hNM))
  have eDoubleNM :
      (Expr.mul (.lit 2)
        (.var "copy.input.count")).evalB B σ2 =
          some (2 * (N * M)) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) e2 ecount
        (by simpa only [hNM2,
            Bop.apply_mul] using hDoubleNM))
  have eRoot :
      (Expr.add (.lit 12)
        (.mul (.lit 2)
          (.var "copy.input.count"))).evalB B σ2 =
            some (12 + 2 * (N * M)) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) e12 eDoubleNM
        (by simpa only [hNM2,
            Bop.apply_add, Bop.apply_mul]
          using hRoot))
  let σ3 := σ2.setVar "copy.rootBase"
    (12 + 2 * (N * M))
  have r3 : Run B
      (.assign "copy.rootBase"
        (.add (.lit 12)
          (.mul (.lit 2)
            (.var "copy.input.count"))))
      σ2 σ3 6 := by
    simpa [σ3, Expr.size] using Run.assign eRoot
  have hq3 : σ3.vars "copy.q" = q := by
    simp [σ3, σ2]
  have eq3 : (Expr.var "copy.q").evalB B σ3 =
      some q := by
    simpa [hq3] using
      (evalB_var (B := B) (σ := σ3)
        (x := "copy.q")
        (by simpa [hq3] using hqB))
  have eDoubleQ :
      (Expr.mul (.lit 2)
        (.var "copy.q")).evalB B σ3 =
          some (2 * q) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit (by omega))
        eq3
        (by simpa only [hq3,
            Bop.apply_mul] using hDoubleQ))
  let σ4 := σ3.setVar "copy.pairWidth" (2 * q)
  have r4 : Run B
      (.assign "copy.pairWidth"
        (.mul (.lit 2) (.var "copy.q")))
      σ3 σ4 4 := by
    simpa [σ4, Expr.size] using Run.assign eDoubleQ
  have hq4 : σ4.vars "copy.q" = q := by
    simpa [σ4] using hq3
  have eq4 : (Expr.var "copy.q").evalB B σ4 =
      some q := by
    simpa [hq4] using
      (evalB_var (B := B) (σ := σ4)
        (x := "copy.q")
        (by simpa [hq4] using hqB))
  have eDoubleQ4 :
      (Expr.mul (.lit 2)
        (.var "copy.q")).evalB B σ4 =
          some (2 * q) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit (by omega))
        eq4
        (by simpa only [hq4,
            Bop.apply_mul] using hDoubleQ))
  have eOne : (Expr.lit 1).evalB B σ4 =
      some 1 := evalB_lit (by omega)
  have eLast :
      (Expr.sub (.mul (.lit 2)
        (.var "copy.q")) (.lit 1)).evalB B σ4 =
          some (2 * (q - 1) + 1) := by
    have hEq : 2 * q - 1 =
        2 * (q - 1) + 1 := by omega
    simpa only [Bop.apply_sub, hEq] using
      (evalB_bin (op := .sub) eDoubleQ4 eOne
        (by simpa only [hq4, Bop.apply_sub,
            hEq] using hLast))
  let σ5 := σ4.setVar "copy.lastPort"
    (2 * (q - 1) + 1)
  have r5 : Run B
      (.assign "copy.lastPort"
        (.sub (.mul (.lit 2)
          (.var "copy.q")) (.lit 1)))
      σ4 σ5 6 := by
    simpa [σ5, Expr.size] using Run.assign eLast
  have hq5 : σ5.vars "copy.q" = q := by
    simpa [σ5] using hq4
  have eq5 : (Expr.var "copy.q").evalB B σ5 =
      some q := by
    simpa [hq5] using
      (evalB_var (B := B) (σ := σ5)
        (x := "copy.q")
        (by simpa [hq5] using hqB))
  have eQ1 :
      (Expr.add (.var "copy.q")
        (.lit 1)).evalB B σ5 =
          some (q + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eq5
        (evalB_lit (by omega))
        (by simpa only [hq5,
            Bop.apply_add] using hQ1))
  let τ := σ5.setVar "copy.copy.count" (q + 1)
  have r6 : Run B
      (.assign "copy.copy.count"
        (.add (.var "copy.q") (.lit 1)))
      σ5 τ 4 := by
    simpa [τ, Expr.size] using Run.assign eQ1
  exact ⟨τ,
    by simpa [setupPurifyInputMap]
      using r1.seq (r2.seq
        (r3.seq (r4.seq (r5.seq r6)))),
    by simp [τ, σ5, σ4, σ3, σ2, σ1],
    by simp [τ, σ5, σ4, σ3, σ2],
    by simp [τ, σ5, σ4, σ3],
    by simp [τ, σ5, σ4],
    by simp [τ, σ5],
    by simp [τ],
    by simp [τ, σ5, σ4, σ3, σ2, σ1],
    by simp [τ, σ5, σ4, σ3, σ2, σ1],
    by simp [τ, σ5, σ4, σ3, σ2, σ1]⟩

end StrongSpernerPurifyInputMapSetupRAM
end FairDivision.FE.Hardness
