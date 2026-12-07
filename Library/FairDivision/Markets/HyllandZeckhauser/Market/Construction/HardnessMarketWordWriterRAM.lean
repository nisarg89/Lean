import Algorithms.Complexity.WordPrograms.HardnessNatHeaderWriterRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagTableWordBridge

/-!
# Exact costed FE market-file writer from a represented tag table

After a graph phase has populated the role-tag array and market size, this
fixed IMP+ program emits both framed dimensions and the complete row-major
three-value rational table. The output is the exact public FE instance
bitstream, represented as zero/one natural words.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- Two equal dimension fields, followed by the table body. -/
def emitMarketWord : Com :=
  .seq (.assign "hdr.v" (.var "market.size"))
    (.seq NatHeaderWriterRAM.emitNatHeader
      (.seq (.assign "hdr.v" (.var "market.size"))
        (.seq NatHeaderWriterRAM.emitNatHeader
          (.seq (.assign "table.count"
            (.mul (.var "market.size") (.var "market.size")))
            (MarketTagTableWriterRAM.emitTagPrefix "market.tags")))))

/-- Exact output and charged instruction count for a represented FE source
market. The graph-to-tag construction is a separate program phase. -/
theorem emitMarketWord_spec {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (B : ℕ) (hB : 2 < B)
    (hsizeB : s.marketSize G * s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.vars "market.size" = s.marketSize G ∧
        σ.arrs "market.tags" = s.marketTagTable G hG)
      emitMarketWord
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      ((20 + 2 * threeValueEntryBitBudget) *
        (s.marketSize G * s.marketSize G) +
          80 * (s.marketSize G).size + 58) := by
  intro σ ⟨hsize, htags⟩
  let A := s.marketSize G
  have hAB : A < B := by
    have hle : A ≤ A * A := Nat.le_mul_self A
    exact hle.trans_lt hsizeB
  have hσAB : σ.vars "market.size" < B := by
    simpa [A, hsize] using hAB
  have hsizeEval :
      (Expr.var "market.size").evalB B σ = some A := by
    simpa only [A, hsize] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.size") hσAB)
  let υ := σ.setVar "hdr.v" A
  have hrSet₁ : Run B (.assign "hdr.v" (.var "market.size"))
      σ υ 2 := by
    simpa [υ, Expr.size] using (Run.assign hsizeEval)
  obtain ⟨θ, hrHead₁, hθout⟩ :=
    NatHeaderWriterRAM.emitNatHeader_spec B A hB hAB
      υ (by simp [υ])
  have hθsize : θ.vars "market.size" = A := by
    rw [hrHead₁.frame_var "market.size" (by decide)]
    simpa [υ, A] using hsize
  have hθtags : θ.arrs "market.tags" = s.marketTagTable G hG := by
    rw [hrHead₁.frame_arr "market.tags" (by decide)]
    simpa [υ] using htags
  have hθAB : θ.vars "market.size" < B := by
    simpa [hθsize] using hAB
  have hsizeEvalθ :
      (Expr.var "market.size").evalB B θ = some A := by
    simpa only [hθsize] using
      (evalB_var (B := B) (σ := θ)
        (x := "market.size") hθAB)
  let κ := θ.setVar "hdr.v" A
  have hrSet₂ : Run B (.assign "hdr.v" (.var "market.size"))
      θ κ 2 := by
    simpa [κ, Expr.size] using (Run.assign hsizeEvalθ)
  obtain ⟨«λ», hrHead₂, «hλout»⟩ :=
    NatHeaderWriterRAM.emitNatHeader_spec B A hB hAB
      κ (by simp [κ])
  have «hλsize» : «λ».vars "market.size" = A := by
    rw [hrHead₂.frame_var "market.size" (by decide)]
    simpa [κ] using hθsize
  have «hλtags» : «λ».arrs "market.tags" = s.marketTagTable G hG := by
    rw [hrHead₂.frame_arr "market.tags" (by decide)]
    simpa [κ] using hθtags
  have «hλAB» : «λ».vars "market.size" < B := by
    simpa [«hλsize»] using hAB
  have «hλEval» :
      (Expr.var "market.size").evalB B «λ» = some A := by
    simpa only [«hλsize»] using
      (evalB_var (B := B) (σ := «λ»)
        (x := "market.size") «hλAB»)
  have hproduct :
      (Expr.mul (.var "market.size")
        (.var "market.size")).evalB B «λ» =
          some (A * A) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) «hλEval» «hλEval» hsizeB)
  let μ := «λ».setVar "table.count" (A * A)
  have hrCount : Run B
      (.assign "table.count"
        (.mul (.var "market.size") (.var "market.size")))
      «λ» μ 4 := by
    simpa [μ, Expr.size] using (Run.assign hproduct)
  obtain ⟨τ, hrBody, hτout⟩ :=
    s.marketTagTableWriter_public_body G hG B hB
      hsizeB μ (by simpa [μ] using «hλtags»)
      (by simp [μ, A])
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitMarketWord, A] using
      (hrSet₁.seq (hrHead₁.seq
        (hrSet₂.seq (hrHead₂.seq
          (hrCount.seq hrBody))))).mono (by dsimp [A]; omega)
  · change τ.out = σ.out ++ _
    rw [hτout]
    change («λ».out ++ _) = _
    rw [«hλout»]
    change ((θ.out ++ _) ++ _) = _
    rw [hθout]
    simp [υ, κ, μ, A, FairDivision.FE.rationalInstanceBits,
      bitWords, List.map_append, List.append_assoc]

end ThresholdMarketScale
end FairDivision.FE.Hardness
