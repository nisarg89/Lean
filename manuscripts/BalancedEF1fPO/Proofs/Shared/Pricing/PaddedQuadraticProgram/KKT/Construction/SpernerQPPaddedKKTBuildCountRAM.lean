import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTParserCountsRAM
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter

/-!
# Fixed flat padded-LP datum count

The generic rational-array builder needs one count register equal to matrix
entries plus right-hand-side entries plus objective entries.  The padded row
and split-column counts have already been computed from retained FE n,m.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTBuildCountRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def initializeBuildCount : Com :=
  .assign "build.count"
    (.add (.add (.mul (.var "fe.rows") (.var "fe.split"))
      (.var "fe.rows")) (.var "fe.split"))

theorem initializeBuildCount_spec (B R S : ℕ)
    (hCountB : R * S + R + S < B) :
    Spec B
      (fun σ => σ.vars "fe.rows" = R ∧
        σ.vars "fe.split" = S)
      initializeBuildCount
      (fun _ τ => τ.vars "build.count" = R * S + R + S)
      12 := by
  intro σ hσ
  rcases hσ with ⟨hR, hS⟩
  have hRB : R < B := by omega
  have hSB : S < B := by omega
  have hmulB : R * S < B := by omega
  have hleftB : R * S + R < B := by omega
  have eR : (Expr.var "fe.rows").evalB B σ = some R := by
    simpa only [hR] using
      (evalB_var (B := B) (σ := σ) (x := "fe.rows")
        (by rw [hR]; exact hRB))
  have eS : (Expr.var "fe.split").evalB B σ = some S := by
    simpa only [hS] using
      (evalB_var (B := B) (σ := σ) (x := "fe.split")
        (by rw [hS]; exact hSB))
  have eMul :
      (Expr.mul (.var "fe.rows") (.var "fe.split")).evalB B σ =
        some (R * S) := by
    apply evalB_bin eR eS
    simpa only [Bop.apply_mul] using hmulB
  have eLeft :
      (Expr.add (.mul (.var "fe.rows") (.var "fe.split"))
        (.var "fe.rows")).evalB B σ = some (R * S + R) := by
    apply evalB_bin eMul eR
    simpa only [Bop.apply_add] using hleftB
  have eAll :
      (Expr.add
        (.add (.mul (.var "fe.rows") (.var "fe.split"))
          (.var "fe.rows")) (.var "fe.split")).evalB B σ =
        some (R * S + R + S) := by
    apply evalB_bin eLeft eS
    simpa only [Bop.apply_add] using hCountB
  have hr : Run B initializeBuildCount σ
      (σ.setVar "build.count" (R * S + R + S)) 8 := by
    simpa only [initializeBuildCount, Expr.size] using
      (Run.assign (x := "build.count") eAll)
  refine ⟨_, hr.mono (by omega), ?_⟩
  simp [Env.setVar]

end FairDivision.FE.SpernerQPPaddedKKTBuildCountRAM
