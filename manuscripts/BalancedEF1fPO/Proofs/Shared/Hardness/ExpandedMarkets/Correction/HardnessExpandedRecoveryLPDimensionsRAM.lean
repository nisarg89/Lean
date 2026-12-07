import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPClassifierSpec
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPClassifierSpec
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Physical dimensions of both source-allocation recovery LPs

Both programs compute every dimension and flat loop count from the
single source-agent count.  The equations below identify those machine
registers with the exact finite row and variable types of the LPs.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

namespace SourceColumnLP

def prepareColumnDimensionsRAM : Com :=
  .seq (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n")))
    (.seq (.assign "fe.m" (.var "fe.n"))
      (.seq (.assign "fe.rows"
        (.add (.add (.mul (.lit 2) (.var "fe.n2"))
          (.mul (.lit 4) (.var "fe.n"))) (.lit 1)))
        (.seq (.assign "fe.split" (.add (.var "fe.n2") (.var "fe.n")))
          (.seq (.assign "build.count"
            (.add (.add (.mul (.var "fe.rows") (.var "fe.split"))
              (.var "fe.rows")) (.var "fe.split")))
            (.assign "fe.bank.length"
              (.add (.add (.add (.var "fe.n2") (.var "fe.n"))
                (.var "fe.n")) (.lit 1)))))))

theorem prepareColumnDimensionsRAM_spec
    (n B : ℕ) (hWidth : ColumnClassifierWidth n B) :
    Spec B (fun σ => σ.vars "fe.n" = n)
      prepareColumnDimensionsRAM
      (fun _ τ => τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = n ∧ τ.vars "fe.n2" = n * n ∧
        τ.vars "fe.rows" = Fintype.card (Constraint n) ∧
        τ.vars "fe.split" = Fintype.card (Variable n) ∧
        τ.vars "build.count" = entryCount n ∧
        τ.vars "fe.bank.length" = n * n + n + n + 1)
      36 := by
  have hRows : Fintype.card (Constraint n) = 2 * (n * n) + 4 * n + 1 := by
    rw [row_card]
    omega
  have hCols := var_card n
  have hCount : entryCount n =
      (2 * (n * n) + 4 * n + 1) * (n * n + n) +
        (2 * (n * n) + 4 * n + 1) + (n * n + n) := by
    simp [entryCount, hRows, hCols]
  have hLinear : entryCount n + n * n + n + 16 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  intro σ hnσ
  run_vcg
  all_goals simp_all [prepareColumnDimensionsRAM, hRows, hCols, hCount,
    Bop.apply_add, Bop.apply_mul]
  all_goals omega

end SourceColumnLP

namespace SupportCorrectionLP

def prepareCorrectionDimensionsRAM : Com :=
  .seq (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n")))
    (.seq (.assign "fe.m" (.var "fe.n"))
      (.seq (.assign "fe.rows"
        (.add (.add (.mul (.lit 4) (.var "fe.n"))
          (.mul (.lit 3) (.var "fe.n2"))) (.lit 1)))
        (.seq (.assign "fe.split" (.add (.var "fe.n2") (.var "fe.n2")))
          (.seq (.assign "build.count"
            (.add (.add (.mul (.var "fe.rows") (.var "fe.split"))
              (.var "fe.rows")) (.var "fe.split")))
            (.assign "fe.bank.length" (.add (.var "fe.n2") (.lit 1)))))))

theorem prepareCorrectionDimensionsRAM_spec
    (n B : ℕ) (hWidth : CorrectionClassifierWidth n B) :
    Spec B (fun σ => σ.vars "fe.n" = n)
      prepareCorrectionDimensionsRAM
      (fun _ τ => τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = n ∧ τ.vars "fe.n2" = n * n ∧
        τ.vars "fe.rows" = Fintype.card (Constraint n) ∧
        τ.vars "fe.split" = Fintype.card (Variable n) ∧
        τ.vars "build.count" = entryCount n ∧
        τ.vars "fe.bank.length" = n * n + 1)
      32 := by
  have hRows : Fintype.card (Constraint n) = 4 * n + 3 * (n * n) + 1 := by
    rw [row_card]
    omega
  have hCols := var_card n
  have hCount : entryCount n =
      (4 * n + 3 * (n * n) + 1) * (n * n + n * n) +
        (4 * n + 3 * (n * n) + 1) + (n * n + n * n) := by
    simp [entryCount, hRows, hCols]
  have hLinear : entryCount n + n * n + n + 12 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  intro σ hnσ
  run_vcg
  all_goals simp_all [prepareCorrectionDimensionsRAM, hRows, hCols, hCount,
    Bop.apply_add, Bop.apply_mul]
  all_goals omega

end SupportCorrectionLP
end FairDivision.FE.Hardness
