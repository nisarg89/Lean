import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawSourceRAM
import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackPreservation
import Mathlib.Tactic

/-!
# Fixed physical copy-count and feedback-count setup

From the three parsed unary source dimensions, one fixed RAM command
computes the manuscript's `3*N*M^2` copies, the `K-1` PURIFY count,
and the count/stride registers used by the feedback and sorter stages.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPaperCountsSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

private def v (s : String) : Expr := .var s

private theorem evalCountVar {B : ℕ} (σ : Env) (name : String) (value : ℕ)
    (hread : σ.vars name = value) (hvalue : value < B) :
    (v name).evalB B σ = some value := by
  simpa only [v, hread] using
    (evalB_var (B := B) (σ := σ) (x := name) (by simpa only [hread] using hvalue))
private def c (n : ℕ) : Expr := .lit n

/-- All arithmetic is bounded-word arithmetic, with intermediate
products stored in public scalar registers. -/
def setupPaperCounts : Com :=
  .seq (.assign "paper.nm"
      (.mul (v "source.N") (v "source.M")))
    (.seq (.assign "paper.copyCount"
        (.mul (.mul (c 3) (v "paper.nm"))
          (v "source.M")))
      (.seq (.assign "paper.q"
          (.sub (v "paper.copyCount") (c 1)))
        (.seq (.assign "sorter.copy.limit"
            (v "paper.copyCount"))
          (.seq (.assign "feedback.unary.limit"
              (v "source.M"))
            (.seq (.assign "feedback.sampleStride"
                (.mul (c 2) (v "paper.nm")))
              (.seq (.assign "feedback.i.limit"
                  (v "paper.nm"))
                (.assign "sorter.coordinate.limit"
                  (v "source.N"))))))))

/-- Exact scalar state after the fixed count program. The upper
bounds on intermediate products are included because the IMP+
semantics checks every arithmetic result against `B`. -/
theorem setupPaperCounts_run
    (B N M gates : ℕ) (σ : Env)
    (hB : 3 < B)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hNB : N < B) (hMB : M < B)
    (hNM : N * M < B)
    (hThreeNM : 3 * (N * M) < B)
    (hStride : 2 * (N * M) < B)
    (hK : paperCopyCount N M < B)
    (hSourceN : σ.vars "source.N" = N)
    (hSourceM : σ.vars "source.M" = M)
    (hSourceG : σ.vars "source.gates" = gates) :
    ∃ τ, Run B setupPaperCounts σ τ 26 ∧
      τ.vars "paper.nm" = N * M ∧
      τ.vars "paper.copyCount" =
        paperCopyCount N M ∧
      τ.vars "paper.q" = paperPurifyGates N M ∧
      τ.vars "sorter.copy.limit" =
        paperCopyCount N M ∧
      τ.vars "feedback.unary.limit" = M ∧
      τ.vars "feedback.sampleStride" =
        2 * N * M ∧
      τ.vars "feedback.i.limit" = N * M ∧
      τ.vars "sorter.coordinate.limit" = N ∧
      τ.vars "source.N" = N ∧
      τ.vars "source.M" = M ∧
      τ.vars "source.gates" = gates := by
  have eN : (v "source.N").evalB B σ =
      some N := by
    simpa [v, hSourceN] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.N")
        (by simpa [hSourceN] using hNB))
  have eM : (v "source.M").evalB B σ =
      some M := by
    simpa [v, hSourceM] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.M")
        (by simpa [hSourceM] using hMB))
  have eNM :
      (Expr.mul (v "source.N")
        (v "source.M")).evalB B σ =
          some (N * M) := by
    simpa [v, Bop.apply_mul] using
      (evalB_bin (op := .mul) eN eM hNM)
  let σ₁ := σ.setVar "paper.nm" (N * M)
  have rNM : Run B
      (.assign "paper.nm"
        (.mul (v "source.N") (v "source.M")))
      σ σ₁ 4 := by
    simpa [σ₁, v, Expr.size] using
      (Run.assign eNM)
  have eThree : (c 3).evalB B σ₁ =
      some 3 := evalB_lit (by omega)
  have eNM₁ : (v "paper.nm").evalB B σ₁ =
      some (N * M) := by
    exact evalCountVar σ₁ "paper.nm" _ (by simp [σ₁]) hNM
  have eThreeNM :
      (Expr.mul (c 3) (v "paper.nm")).evalB B σ₁ =
        some (3 * (N * M)) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) eThree eNM₁ hThreeNM)
  have eM₁ : (v "source.M").evalB B σ₁ =
      some M := by
    exact evalCountVar σ₁ "source.M" M (by simp [σ₁, hSourceM]) hMB
  have eK :
      (Expr.mul
        (.mul (c 3) (v "paper.nm"))
        (v "source.M")).evalB B σ₁ =
          some (paperCopyCount N M) := by
    have he := evalB_bin (op := .mul) eThreeNM eM₁
      (by simpa [paperCopyCount, Bop.apply_mul,
        Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using hK)
    simpa [paperCopyCount,
      Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm, Bop.apply_mul]
      using he
  let σ₂ := σ₁.setVar "paper.copyCount"
    (paperCopyCount N M)
  have rK : Run B
      (.assign "paper.copyCount"
        (.mul (.mul (c 3) (v "paper.nm"))
          (v "source.M")))
      σ₁ σ₂ 6 := by
    simpa [σ₂, c, v, Expr.size] using
      (Run.assign eK)
  have hKPos : 0 < paperCopyCount N M :=
    paperCopyCount_pos N M hN hM
  have hq : paperPurifyGates N M =
      paperCopyCount N M - 1 := rfl
  have eK₂ : (v "paper.copyCount").evalB B σ₂ =
      some (paperCopyCount N M) := by
    exact evalCountVar σ₂ "paper.copyCount" _ (by simp [σ₂]) hK
  have eOne : (c 1).evalB B σ₂ =
      some 1 := evalB_lit (by omega)
  have eq :
      (Expr.sub (v "paper.copyCount")
        (c 1)).evalB B σ₂ =
          some (paperPurifyGates N M) := by
    have he := evalB_bin (op := .sub) eK₂ eOne
      (by change paperCopyCount N M - 1 < B; omega)
    simpa [hq, Bop.apply_sub] using he
  let σ₃ := σ₂.setVar "paper.q"
    (paperPurifyGates N M)
  have rq : Run B
      (.assign "paper.q"
        (.sub (v "paper.copyCount") (c 1)))
      σ₂ σ₃ 4 := by
    simpa [σ₃, v, c, Expr.size] using
      (Run.assign eq)
  have eK₃ : (v "paper.copyCount").evalB B σ₃ =
      some (paperCopyCount N M) := by
    exact evalCountVar σ₃ "paper.copyCount" _ (by simp [σ₃, σ₂]) hK
  let σ₄ := σ₃.setVar "sorter.copy.limit"
    (paperCopyCount N M)
  have rCopy : Run B
      (.assign "sorter.copy.limit"
        (v "paper.copyCount"))
      σ₃ σ₄ 2 := by
    simpa [σ₄, v, Expr.size] using
      (Run.assign eK₃)
  have eM₄ : (v "source.M").evalB B σ₄ =
      some M := by
    exact evalCountVar σ₄ "source.M" M (by simp [σ₄, σ₃, σ₂, σ₁, hSourceM]) hMB
  let σ₅ := σ₄.setVar "feedback.unary.limit" M
  have rUnary : Run B
      (.assign "feedback.unary.limit"
        (v "source.M"))
      σ₄ σ₅ 2 := by
    simpa [σ₅, v, Expr.size] using
      (Run.assign eM₄)
  have eTwo : (c 2).evalB B σ₅ =
      some 2 := evalB_lit (by omega)
  have eNM₅ : (v "paper.nm").evalB B σ₅ =
      some (N * M) := by
    exact evalCountVar σ₅ "paper.nm" _ (by simp [σ₅, σ₄, σ₃, σ₂, σ₁]) hNM
  have eStride :
      (Expr.mul (c 2) (v "paper.nm")).evalB B σ₅ =
        some (2 * (N * M)) := by
    simpa [Bop.apply_mul] using
      (evalB_bin (op := .mul) eTwo eNM₅ hStride)
  let σ₆ := σ₅.setVar "feedback.sampleStride"
    (2 * (N * M))
  have rStride : Run B
      (.assign "feedback.sampleStride"
        (.mul (c 2) (v "paper.nm")))
      σ₅ σ₆ 4 := by
    simpa [σ₆, c, v, Expr.size] using
      (Run.assign eStride)
  have eNM₆ : (v "paper.nm").evalB B σ₆ =
      some (N * M) := by
    exact evalCountVar σ₆ "paper.nm" _ (by simp [σ₆, σ₅, σ₄, σ₃, σ₂, σ₁]) hNM
  let σ₇ := σ₆.setVar "feedback.i.limit"
    (N * M)
  have rFeedback : Run B
      (.assign "feedback.i.limit"
        (v "paper.nm"))
      σ₆ σ₇ 2 := by
    simpa [σ₇, v, Expr.size] using
      (Run.assign eNM₆)
  have eN₇ : (v "source.N").evalB B σ₇ =
      some N := by
    exact evalCountVar σ₇ "source.N" N
      (by simp [σ₇, σ₆, σ₅, σ₄, σ₃, σ₂, σ₁, hSourceN]) hNB
  let τ := σ₇.setVar "sorter.coordinate.limit" N
  have rCoord : Run B
      (.assign "sorter.coordinate.limit"
        (v "source.N"))
      σ₇ τ 2 := by
    simpa [τ, v, Expr.size] using
      (Run.assign eN₇)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [setupPaperCounts,
      Nat.add_assoc] using
      rNM.seq (rK.seq (rq.seq
        (rCopy.seq (rUnary.seq
          (rStride.seq (rFeedback.seq rCoord))))))
  all_goals simp [τ, σ₇, σ₆, σ₅,
    σ₄, σ₃, σ₂, σ₁, hSourceN,
    hSourceM, hSourceG,
    paperCopyCount, paperPurifyGates,
    Nat.mul_assoc]

end StrongSpernerPaperCountsSetupRAM
end FairDivision.FE.Hardness
