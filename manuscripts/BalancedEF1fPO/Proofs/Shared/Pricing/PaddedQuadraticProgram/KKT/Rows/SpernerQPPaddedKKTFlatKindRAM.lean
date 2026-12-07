import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTBuildCountRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed three-way flat LP datum dispatch

A flat Lax program tape stores matrix coefficients first, then RHS
coefficients, then objective coefficients. This fixed IMP+ command classifies
one `build.i` and stores its zero-based offset within the selected block.
The branch code is `0` for matrix, `1` for RHS, and `2` for objective.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTFlatKindRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Pure block number for one flat program index. -/
def kind (R S i : ℕ) : ℕ :=
  if i < R * S then 0 else if i < R * S + R then 1 else 2

/-- Pure offset inside the selected matrix/RHS/objective block. -/
def blockLocal (R S i : ℕ) : ℕ :=
  if i < R * S then i
  else if i < R * S + R then i - R * S
  else i - (R * S + R)

def classifyFlatData : Com :=
  .seq (.assign "select.matrixCount"
      (.mul (.var "fe.rows") (.var "fe.split")))
    (.ite (.lt (.var "build.i") (.var "select.matrixCount"))
      (.seq (.assign "select.kind" (.lit 0))
        (.assign "select.blockLocal" (.var "build.i")))
      (.ite (.lt (.var "build.i")
          (.add (.var "select.matrixCount") (.var "fe.rows")))
        (.seq (.assign "select.kind" (.lit 1))
          (.assign "select.blockLocal"
            (.sub (.var "build.i") (.var "select.matrixCount"))))
        (.seq (.assign "select.kind" (.lit 2))
          (.assign "select.blockLocal"
            (.sub (.var "build.i")
              (.add (.var "select.matrixCount") (.var "fe.rows")))))))

theorem classifyFlatData_spec (B R S : ℕ)
    (i : Fin (R * S + R + S))
    (hB : 2 < B) (hCountB : R * S + R + S < B) :
    Spec B
      (fun σ => σ.vars "fe.rows" = R ∧
        σ.vars "fe.split" = S ∧ σ.vars "build.i" = i.val ∧
        σ.vars "build.count" = R * S + R + S)
      classifyFlatData
      (fun _ τ => τ.vars "select.matrixCount" = R * S ∧
        τ.vars "select.kind" = kind R S i.val ∧
        τ.vars "select.blockLocal" = blockLocal R S i.val ∧
        τ.vars "fe.rows" = R ∧ τ.vars "fe.split" = S ∧
        τ.vars "build.i" = i.val ∧
        τ.vars "build.count" = R * S + R + S)
      50 := by
  have hiB : i.val < B := i.isLt.trans hCountB
  have hRB : R < B := by omega
  have hSB : S < B := by omega
  have hmulB : R * S < B := by omega
  have hsumB : R * S + R < B := by omega
  have hlocalB : blockLocal R S i.val < B := by
    unfold blockLocal
    split_ifs <;> omega
  rintro σ ⟨hR, hS, hi, hcount⟩
  unfold classifyFlatData
  run_vcg
  all_goals simp [Env.setVar, Bop.apply_mul, Bop.apply_add,
    Bop.apply_sub, hR, hS, hi, hcount] at *
  all_goals simp_all [kind, blockLocal]
  all_goals first | omega | (split_ifs at * <;> omega)

/-- The block-blockLocal offset has the exact dependent bound needed to index
the corresponding program family. -/
theorem local_bounds (R S : ℕ)
    (i : Fin (R * S + R + S)) :
    (kind R S i.val = 0 → blockLocal R S i.val < R * S) ∧
    (kind R S i.val = 1 → blockLocal R S i.val < R) ∧
    (kind R S i.val = 2 → blockLocal R S i.val < S) := by
  have hi : i.val < R * S + R + S := i.isLt
  by_cases hmatrix : i.val < R * S
  · simp [kind, blockLocal, hmatrix]
  · by_cases hrhs : i.val < R * S + R
    · simp [kind, blockLocal, hmatrix, hrhs] <;> omega
    · simp [kind, blockLocal, hmatrix, hrhs] <;> omega

end FairDivision.FE.SpernerQPPaddedKKTFlatKindRAM
