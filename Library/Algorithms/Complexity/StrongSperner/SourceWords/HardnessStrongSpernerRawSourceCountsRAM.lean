import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryTripleRAM
import Mathlib.Tactic

/-!
# Count registers for the two raw StrongSperner descriptor tables

The unary header has already read N and the original Boolean gate
count. This fixed two-assignment command copies them to the physical
loop bounds.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawSourceCountsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def setRawSourceCounts : Com :=
  .seq
    (.assign "raw.gate.count" (.var "source.gates"))
    (.assign "source.output.count" (.var "source.N"))

theorem setRawSourceCounts_spec
    (B N gates : ℕ) (hN : N < B)
    (hgates : gates < B) :
    Spec B
      (fun σ => σ.vars "source.N" = N ∧
        σ.vars "source.gates" = gates)
      setRawSourceCounts
      (fun σ τ =>
        τ.vars "raw.gate.count" = gates ∧
        τ.vars "source.output.count" = N ∧
        τ.vars "source.N" = N ∧
        τ.vars "source.gates" = gates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out ∧
        τ.arrs = σ.arrs)
      4 := by
  intro σ ⟨hn, hg⟩
  have eg : (Expr.var "source.gates").evalB B σ =
      some gates := by
    simpa [hg] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.gates")
        (by simpa [hg] using hgates))
  let υ := σ.setVar "raw.gate.count" gates
  have rg : Run B
      (.assign "raw.gate.count" (.var "source.gates"))
      σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign eg
  have en : (Expr.var "source.N").evalB B υ =
      some N := by
    have hnυ : υ.vars "source.N" = N := by
      simpa [υ, Env.setVar] using hn
    simpa [hnυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "source.N")
        (by simpa [hnυ] using hN))
  let τ := υ.setVar "source.output.count" N
  have rn : Run B
      (.assign "source.output.count" (.var "source.N"))
      υ τ 2 := by
    simpa [τ, Expr.size] using Run.assign en
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [setRawSourceCounts] using rg.seq rn
  · simp [τ, υ]
  · simp [τ]
  · simpa [τ, υ] using hn
  · simpa [τ, υ] using hg
  · simp [τ, υ]
  · simp [τ, υ]
  · simp [τ, υ]

end StrongSpernerRawSourceCountsRAM
end FairDivision.FE.Hardness
