import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicFramePrefixCopyRAM
import Mathlib.Tactic

/-!
# Fixed physical packing of a split public answer frame

The public bitstream begins with a self-delimiting source-word length.
After that header, this fixed command sees `source ++ answer`. It copies
exactly the source prefix, inserts one fixed natural cell containing the sentinel 2, and copies the answer suffix. Its output is the numeric
payload required by the already constructed circuit-to-graph-and-answer
machine. The command contains no source or answer literals.

The theorem concerns every canonical outer frame, including a malformed
source circuit or HZ answer. The safe handling of a malformed outer
length field is a separate physical-reader obligation.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicFrameSentinelTailPackRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZAnswerFrameCopyRAM
open HZPublicFramePrefixCopyRAM

/-- Fixed command after the public source-length field has been read.
`input.remaining` is the length of both remaining bit words, and
`graph.header.decoded` is the source-word length. -/
def packSplitSourceSentinel : Com :=
  .seq
    (.assign "pack.answer.count"
      (.sub (.var "input.remaining")
        (.var "graph.header.decoded")))
    (.seq
      (.assign "pack.count"
        (.var "graph.header.decoded"))
      (.seq copyAnswerPayload
        (.seq (.write (.lit 2))
          (.seq
            (.assign "pack.count"
              (.var "pack.answer.count"))
            copyAnswerPayload))))

/-- Exact source/answer tape packing on every correctly framed pair of
Boolean words. The source need not be a valid Pure-Circuit word. -/
theorem packSplitSourceSentinel_spec
    (B : ℕ) (source answer : List Bool)
    (hB : 2 < B)
    (hSourceB : source.length < B)
    (hAnswerB : answer.length < B)
    (hTotalB : source.length + answer.length < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.header.decoded" = source.length ∧
        σ.vars "input.remaining" =
          source.length + answer.length ∧
        σ.inp =
          bitWords source ++ bitWords answer)
      packSplitSourceSentinel
      (fun σ τ =>
        τ.out = σ.out ++
          (bitWords source ++
            2 :: bitWords answer) ∧
        τ.inp = [])
      (11 * (source.length + answer.length) + 22) := by
  intro σ ⟨hdecoded, hremaining, hinp⟩
  have hOne : 1 < B := by omega
  have hremEval :
      (Expr.var "input.remaining").evalB B σ =
        some (source.length + answer.length) := by
    apply evalB_var_iff.mpr
    exact ⟨hremaining.symm,
      by simpa only [hremaining] using hTotalB⟩
  have hsrcEval :
      (Expr.var "graph.header.decoded").evalB B σ =
        some source.length := by
    apply evalB_var_iff.mpr
    exact ⟨hdecoded.symm,
      by simpa only [hdecoded] using hSourceB⟩
  have hsubEval :
      (Expr.sub (.var "input.remaining")
        (.var "graph.header.decoded")).evalB B σ =
          some answer.length := by
    simpa only [Bop.apply_sub,
      Nat.add_sub_cancel_left] using
      (evalB_bin (op := .sub) hremEval hsrcEval
        (by simpa only [Bop.apply_sub,
          Nat.add_sub_cancel_left]
          using hAnswerB))
  let υ := σ.setVar "pack.answer.count"
    answer.length
  have hrAnswerCount : Run B
      (.assign "pack.answer.count"
        (.sub (.var "input.remaining")
          (.var "graph.header.decoded")))
      σ υ 4 := by
    simpa [υ, Expr.size] using
      Run.assign hsubEval
  have hdecodedυ :
      υ.vars "graph.header.decoded" =
        source.length := by
    rw [hrAnswerCount.frame_var
      "graph.header.decoded" (by decide)]
    exact hdecoded
  have hAnswerCountυ :
      υ.vars "pack.answer.count" =
        answer.length := by
    simp [υ, Env.setVar]
  have hsourceEval :
      (Expr.var "graph.header.decoded").evalB B υ =
        some source.length := by
    apply evalB_var_iff.mpr
    exact ⟨hdecodedυ.symm,
      by simpa only [hdecodedυ] using hSourceB⟩
  let θ := υ.setVar "pack.count"
    source.length
  have hrSourceCount : Run B
      (.assign "pack.count"
        (.var "graph.header.decoded"))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      Run.assign hsourceEval
  have hcountθ :
      θ.vars "pack.count" = source.length := by
    simp [θ, Env.setVar]
  have hinθ : θ.inp =
      bitWords source ++ bitWords answer := by
    simpa [θ, υ, Env.setVar] using hinp
  obtain ⟨ρ, hrPrefix, houtρ,
    hinρ, _⟩ :=
    (copySourcePrefix_spec B source answer
      hOne hSourceB)
      θ ⟨hcountθ, hinθ⟩
  have hAnswerCountρ :
      ρ.vars "pack.answer.count" =
        answer.length := by
    rw [hrPrefix.frame_var
      "pack.answer.count" (by decide)]
    simpa [θ, Env.setVar]
      using hAnswerCountυ
  have hevalSentinel :
      (Expr.lit 2).evalB B ρ = some 2 :=
    evalB_lit hB
  let κ : Env := { ρ with
    out := ρ.out ++ [2] }
  have hrWrite : Run B
      (.write (.lit 2))
      ρ κ 2 := by
    simpa [κ, Expr.size] using
      Run.write hevalSentinel
  have hAnswerCountκ :
      κ.vars "pack.answer.count" =
        answer.length := by
    simpa [κ] using hAnswerCountρ
  have hevalCount :
      (Expr.var "pack.answer.count").evalB B κ =
        some answer.length := by
    apply evalB_var_iff.mpr
    exact ⟨hAnswerCountκ.symm,
      by simpa only [hAnswerCountκ] using hAnswerB⟩
  let «λ» := κ.setVar "pack.count"
    answer.length
  have hrCount : Run B
      (.assign "pack.count"
        (.var "pack.answer.count"))
      κ «λ» 2 := by
    simpa [«λ», Expr.size] using
      Run.assign hevalCount
  have «hcountλ» :
      «λ».vars "pack.count" = answer.length := by
    simp [«λ», Env.setVar]
  have «hinλ» :
      «λ».inp = bitWords answer := by
    simpa [«λ», κ, Env.setVar] using hinρ
  obtain ⟨τ, hrAnswer, houtτ,
    hinτ, _⟩ :=
    (copyAnswerPayload_spec B answer
      hOne hAnswerB)
      «λ» ⟨«hcountλ», «hinλ»⟩
  refine ⟨τ, ?_, ?_, hinτ⟩
  · convert
      (hrAnswerCount.seq
        (hrSourceCount.seq
          (hrPrefix.seq
            (hrWrite.seq
              (hrCount.seq hrAnswer))))) using 1 <;>
      simp only [packSplitSourceSentinel, Nat.mul_add] <;> omega
  · rw [houtτ]
    change (ρ.out ++ [2]) ++ bitWords answer =
      σ.out ++ (bitWords source ++ 2 :: bitWords answer)
    rw [houtρ]
    simp [θ, υ, Env.setVar, List.append_assoc]

end HZPublicFrameSentinelTailPackRAM
end FairDivision.FE.Hardness
