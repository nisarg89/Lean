import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionPrefixPhysicalProgram
import Mathlib.Tactic

/-!
# The retained answer suffix and its physical length cell

The two counted scans have consumed exactly the source and graph cells
and their two numeric sentinels. This fixed command computes the answer
length from the original outer input length, writes that length, then
copies the unread Boolean answer cells.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionPrefixAnswerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZAnswerFrameCopyRAM
open HZPublicPairDimensionPrefixPhysicalProgram

/-- The subtraction is safe because the two scans have consumed their
counted segments and exactly two marker cells. -/
theorem writePrefixedAnswerSuffix_spec
    (B : ℕ) (source graph answer : List Bool)
    (hB : 5 < B)
    (hLength : source.length + graph.length +
      answer.length + 5 < B) :
    Spec B
      (fun σ =>
        σ.vars "input.remaining" =
          source.length + graph.length +
            answer.length + 5 ∧
        σ.vars "segment.source.count" = source.length ∧
        σ.vars "segment.graph.count" = graph.length ∧
        σ.inp = bitWords answer)
      writePrefixedAnswerSuffix
      (fun σ τ =>
        τ.out = σ.out ++
          (answer.length :: bitWords answer) ∧
        τ.inp = [] ∧
        τ.vars "pack.count" = answer.length)
      (11 * answer.length + 16) := by
  intro σ ⟨htotal, hsource, hgraph, hin⟩
  have htotalB : σ.vars "input.remaining" < B := by
    omega
  have hsourceB : σ.vars "segment.source.count" < B := by
    omega
  have hgraphB : σ.vars "segment.graph.count" < B := by
    omega
  have hsub₁ :
      (Expr.sub (.var "input.remaining")
        (.var "segment.source.count")).evalB B σ =
          some (graph.length + answer.length + 5) := by
    simpa [Bop.apply_sub, htotal, hsource,
      Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using
      (evalB_bin (op := .sub)
        (evalB_var htotalB)
        (evalB_var hsourceB)
        (by simpa [Bop.apply_sub, htotal,
          hsource] using
          (show σ.vars "input.remaining" -
            σ.vars "segment.source.count" < B by
              omega)))
  have hsub₂ :
      (Expr.sub
        (.sub (.var "input.remaining")
          (.var "segment.source.count"))
        (.var "segment.graph.count")).evalB B σ =
          some (answer.length + 5) := by
    simpa [Bop.apply_sub, hgraph,
      Nat.add_assoc] using
      (evalB_bin (op := .sub) hsub₁
        (evalB_var hgraphB)
        (by simpa [Bop.apply_sub, hgraph] using
          (show (graph.length + answer.length + 5) -
            σ.vars "segment.graph.count" < B by
              omega)))
  have hsub₃ :
      (Expr.sub
        (.sub
          (.sub (.var "input.remaining")
            (.var "segment.source.count"))
          (.var "segment.graph.count"))
        (.lit 5)).evalB B σ =
          some answer.length := by
    simpa [Bop.apply_sub] using
      (evalB_bin (op := .sub) hsub₂
        (evalB_lit (by omega : 5 < B))
        (by simpa [Bop.apply_sub] using
          (show (answer.length + 5) - 5 < B by
            omega)))
  let υ := σ.setVar "pack.count" answer.length
  have ha : Run B
      (.assign "pack.count"
        (.sub (.sub (.sub (.var "input.remaining")
          (.var "segment.source.count"))
          (.var "segment.graph.count")) (.lit 5)))
      σ υ 8 := by
    simpa [υ, Expr.size] using Run.assign hsub₃
  have hval : (Expr.var "pack.count").evalB B υ =
      some answer.length :=
    evalB_var (by simp [υ, Env.setVar]; omega)
  let θ := { υ with out := υ.out ++ [answer.length] }
  have hw : Run B (.write (.var "pack.count"))
      υ θ 2 := by
    simpa [θ, Expr.size] using Run.write hval
  have hθcount : θ.vars "pack.count" =
      answer.length := by simp [θ, υ, Env.setVar]
  have hθinput : θ.inp = bitWords answer := by
    simpa [θ, υ, Env.setVar] using hin
  obtain ⟨τ, hrCopy, hout, hinτ, hcountτ⟩ :=
    (copyAnswerPayload_spec B answer
      (by omega) (by omega))
      θ ⟨hθcount, hθinput⟩
  refine ⟨τ, ?_, ?_, hinτ, hcountτ⟩
  · have hrun := ha.seq (hw.seq hrCopy)
    have hclock : 8 + (2 + (11 * answer.length + 6)) = 11 * answer.length + 16 := by omega
    rw [hclock] at hrun
    exact hrun
  · rw [hout]
    simp [θ, υ, List.append_assoc]

end HZPublicPairDimensionPrefixAnswerRAM
end FairDivision.FE.Hardness
