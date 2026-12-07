import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetCoordinateRAM

/-!
# Counted RAM traversal of all FE threshold vertices

The source graph determines one base offset per high-good block. Given this
precomputed natural array and the decoded HZ price arrays, a single fixed
IMP+ loop visits vertices in source order. Each iteration runs the complete
coordinate command and appends its self-delimiting rational entry. The loop
invariant is the exact prefix of the public FE threshold answer word.

-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Vertex-order base offsets for the 32-price high-good blocks. -/
def highBlockBaseArray : List ℕ :=
  List.ofFn (fun v : Fin n => s.highGoodOffsetBase G v)

/-- The exact output tape after writing the first `i` source vertices. -/
def thresholdPrefixWords
    (p : Fin (s.marketSize G) → ℚ) (i : ℕ) : List ℕ :=
  bitWords (FairDivision.FE.rationalEntriesBits
    ((List.ofFn (s.decodeThresholdOffsetRat G hG p)).take i))

/-- The fixed body loads one base offset, resets the 32-entry scan limit,
reads and writes one coordinate, and advances the source-vertex cursor. -/
def emitThresholdVertexStep
    (_G : ThresholdGraph n) (_hG : _G.IsAdmissible) : Com :=
  .seq (.assign "scan.base"
    (.get "hz.highBases" (.var "answer.i")))
    (.seq (.assign "scan.limit" (.lit s.highGoods))
      (.seq emitThresholdCoordinate
        (.assign "answer.i"
          (.add (.var "answer.i") (.lit 1)))))

/-- Prefix invariant for the complete answer-writing loop. -/
def AnswerWriterInvariant
    (p : Fin (s.marketSize G) → ℚ) (O : List ℕ)
    (σ : Env) : Prop :=
  Represents "hz.price" (List.ofFn p) σ ∧
  σ.arrs "hz.highBases" = s.highBlockBaseArray G ∧
  CoordinateConstants s σ ∧
  σ.vars "answer.count" = n ∧
  σ.vars "answer.i" ≤ n ∧
  σ.out = O ++ s.thresholdPrefixWords G hG p
    (σ.vars "answer.i")

/-- One uniform per-vertex cost, using the arithmetic height rather than
an output-dependent rational size. -/
def vertexInstructionBudget (M : ℕ) : ℕ :=
  9 + 81 * s.highGoods + 17 +
    (72 * M.size + 72 * (2 * M * M).size + 182) +
    144 + (46 * (2 * M * M * M).size + 76)

/-- Each iteration advances by exactly one vertex and appends precisely
its public Boolean rational-entry code. -/
theorem emitThresholdVertexStep_spec
    (B M : ℕ) (p : Fin (s.marketSize G) → ℚ)
    (O : List ℕ)
    (hM : 1 ≤ M)
    (hB₀ : 2 * M ^ 2 + 3 < B)
    (hB₁ : 2 * (2 * M * M) ^ 2 + 3 < B)
    (hB₂ : 2 * (2 * M * M * M) ^ 2 + 3 < B)
    (hN : s.marketSize G < B)
    (hnB : n < B)
    (hp : ∀ g, Height (p g) M)
    (hlower : Height s.lowerEndpoint M)
    (hscale : Height (2 * (s.k : ℚ)) M) :
    Spec B
      (fun σ => s.AnswerWriterInvariant G hG p O σ ∧
        σ.vars "answer.i" < n)
      (s.emitThresholdVertexStep G hG)
      (fun σ τ =>
        s.AnswerWriterInvariant G hG p O τ ∧
        τ.vars "answer.i" = σ.vars "answer.i" + 1)
      (s.vertexInstructionBudget M) := by
  intro σ ⟨⟨hrep, hbases, hconst, hcount, hle, hout⟩, hlt⟩
  let i := σ.vars "answer.i"
  let v : Fin n := ⟨i, hlt⟩
  let base := s.highGoodOffsetBase G v
  have hiB : i < B := hlt.trans hnB
  have hbaseMarket : base < s.marketSize G := by
    have hb := s.highGoodOffsetBase_block_bound G hG v
    have hs : 0 < s.highGoods := by norm_num [highGoods]
    omega
  have hbaseB : base < B := hbaseMarket.trans hN
  have hlimitB : s.highGoods < B := by
    have hb := s.highGoodOffsetBase_block_bound G hG v
    omega
  have hcell :
      (σ.arrs "hz.highBases")[i]? = some base := by
    rw [hbases]
    simp [highBlockBaseArray, base, v, i,hlt]
  have hget :
      (Expr.get "hz.highBases" (.var "answer.i")).evalB B σ =
        some base :=
    evalB_get (evalB_var hiB) hcell hbaseB
  let υ := σ.setVar "scan.base" base
  have hload : Run B
      (.assign "scan.base"
        (.get "hz.highBases" (.var "answer.i")))
      σ υ 3 := by
    simpa [υ, Expr.size] using Run.assign hget
  let θ := υ.setVar "scan.limit" s.highGoods
  have hlimit : Run B
      (.assign "scan.limit" (.lit s.highGoods))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      (Run.assign (evalB_lit hlimitB))
  have hrepθ : Represents "hz.price" (List.ofFn p) θ := by
    simpa [θ, υ, Represents] using hrep
  have hconstθ : CoordinateConstants s θ := by
    simpa [CoordinateConstants,Value,θ,υ,Env.setVar] using hconst
  let z := s.decodeThresholdOffsetRat G hG p
  have hzHeight : Height (z v) (2 * M * M * M) :=
    s.thresholdCoordinate_height_uniform G hG p v
      M hM hp hlower hscale
  have hbudget := s.coordinateInstructionBudget_le
    M (2 * M * M * M) (z v) hzHeight
  obtain ⟨ξ, hcoord, hentry, hrepξ, hconstξ⟩ :=
    s.emitThresholdCoordinate_spec G hG
      B M p v hM hB₀ hB₁ hB₂ hN hp hlower hscale
      θ ⟨hrepθ, by simp [θ, υ, base], by simp [θ], hconstθ⟩
  have hanswerξ : ξ.vars "answer.i" = i := by
    rw [hcoord.frame_var "answer.i" (by decide)]
    simp [θ, υ, i]
  have hcountξ : ξ.vars "answer.count" = n := by
    rw [hcoord.frame_var "answer.count" (by decide)]
    simpa [θ, υ] using hcount
  have hnextB : i + 1 < B := by omega
  have hiEvalξ : (Expr.var "answer.i").evalB B ξ = some i := by
    simpa only [hanswerξ] using
      (evalB_var (B := B) (σ := ξ) (x := "answer.i")
        (by simpa only [hanswerξ] using hiB))
  have hincExpr :
      (Expr.add (.var "answer.i") (.lit 1)).evalB B ξ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEvalξ
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hnextB))
  let τ := ξ.setVar "answer.i" (i + 1)
  have hinc : Run B
      (.assign "answer.i"
        (.add (.var "answer.i") (.lit 1))) ξ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hincExpr
  have hrun : Run B (s.emitThresholdVertexStep G hG) σ τ
      (s.vertexInstructionBudget M) := by
    simpa only [emitThresholdVertexStep] using
      (hload.seq
        (hlimit.seq
          (hcoord.seq hinc))).mono (K' := s.vertexInstructionBudget M) (by
            dsimp only [vertexInstructionBudget]
            dsimp only [z] at hbudget
            omega)
  have hbasesτ : τ.arrs "hz.highBases" =
      s.highBlockBaseArray G := by
    rw [hrun.frame_arr "hz.highBases" (by change "hz.highBases" ∉ emitThresholdCoordinate.warrs; decide)]
    exact hbases
  have hrepτ : Represents "hz.price" (List.ofFn p) τ := by
    simpa [τ, Represents] using hrepξ
  have hconstτ : CoordinateConstants s τ := by
    rcases hconstξ with ⟨hl, hs, hz, ho⟩
    exact ⟨value_frame hinc (by decide) (by decide) (by decide) hl,
      value_frame hinc (by decide) (by decide) (by decide) hs,
      value_frame hinc (by decide) (by decide) (by decide) hz,
      value_frame hinc (by decide) (by decide) (by decide) ho⟩
  have houtτ : τ.out =
      O ++ s.thresholdPrefixWords G hG p (i + 1) := by
    change ξ.out = _
    rw [hentry]
    have houtθ : θ.out = σ.out := rfl
    rw [houtθ, hout]
    unfold thresholdPrefixWords
    have hiList : i < (List.ofFn z).length := by
      simpa using hlt
    rw [List.take_succ_eq_append_getElem hiList]
    simp [FairDivision.FE.rationalEntriesBits,
      bitWords, List.flatMap_append, List.map_append,
      List.append_assoc, z, v,i]
  refine ⟨τ, hrun, ?_, by simp [τ, i]⟩
  refine ⟨hrepτ, hbasesτ, hconstτ, ?_, ?_, ?_⟩
  · simpa [τ] using hcountξ
  · simpa [τ] using Nat.succ_le_of_lt hlt
  · simpa [τ] using houtτ

/-- Initialize the source-vertex cursor and write the entire FE answer. -/
def emitAllThresholdVertices
    (G : ThresholdGraph n) (hG : G.IsAdmissible) : Com :=
  .seq (.assign "answer.i" (.lit 0))
    (.while (.lt (.var "answer.i") (.var "answer.count"))
      (s.emitThresholdVertexStep G hG))

/-- A fixed IMP+ loop writes exactly the public threshold answer from a
represented HZ price vector and represented high-block bases. -/
theorem emitAllThresholdVertices_spec
    (B M : ℕ) (p : Fin (s.marketSize G) → ℚ)
    (hM : 1 ≤ M)
    (hB₀ : 2 * M ^ 2 + 3 < B)
    (hB₁ : 2 * (2 * M * M) ^ 2 + 3 < B)
    (hB₂ : 2 * (2 * M * M * M) ^ 2 + 3 < B)
    (hN : s.marketSize G < B)
    (hnB : n < B)
    (hp : ∀ g, Height (p g) M)
    (hlower : Height s.lowerEndpoint M)
    (hscale : Height (2 * (s.k : ℚ)) M) :
    Spec B
      (fun σ =>
        Represents "hz.price" (List.ofFn p) σ ∧
        σ.arrs "hz.highBases" = s.highBlockBaseArray G ∧
        CoordinateConstants s σ ∧
        σ.vars "answer.count" = n)
      (s.emitAllThresholdVertices G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdAnswerBits
            (s.decodeThresholdOffsetRat G hG p)) ∧
        τ.vars "answer.i" = n)
      ((s.vertexInstructionBudget M + 4) * n + 6) := by
  let I := s.AnswerWriterInvariant G hG p
  intro σ ⟨hrep, hbases, hconst, hcount⟩
  have hpre : I σ.out (σ.setVar "answer.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Represents] using hrep
    · simpa using hbases
    · rcases hconst with ⟨hl, hs, hz, ho⟩
      exact ⟨by simpa [Value] using hl,
        by simpa [Value] using hs,
        by simpa [Value] using hz,
        by simpa [Value] using ho⟩
    · simpa using hcount
    · simp
    · simp [thresholdPrefixWords,
        FairDivision.FE.rationalEntriesBits, bitWords]
  have hloop := Spec.forRangeZero "answer.i" "answer.count"
    (I σ.out) n (s.vertexInstructionBudget M)
    hnB
    (fun _ h => h.2.2.2.2.1)
    (fun _ h => h.2.2.2.1)
    (s.emitThresholdVertexStep_spec G hG B M p σ.out
      hM hB₀ hB₁ hB₂ hN hnB hp hlower hscale)
  obtain ⟨τ, hrun, hfinal, hindex⟩ := hloop σ hpre
  have hout : τ.out = σ.out ++ bitWords
      (thresholdAnswerBits
        (s.decodeThresholdOffsetRat G hG p)) := by
    have h := hfinal.2.2.2.2.2
    rw [hindex] at h
    have takeEq : (List.ofFn (s.decodeThresholdOffsetRat G hG p)).take n = _ :=
      List.take_of_length_le (by simp)
    simpa only [thresholdPrefixWords,thresholdAnswerBits,takeEq] using h
  exact ⟨τ, by simpa [emitAllThresholdVertices]
      using hrun, hout, hindex⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
