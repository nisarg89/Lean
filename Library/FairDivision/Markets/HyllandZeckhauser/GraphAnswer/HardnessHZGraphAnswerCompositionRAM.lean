import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerPolynomialBound

/-!
# FE Section 4 graph preprocessing followed by HZ-answer decoding

The same graph table producer used by the market writer supplies the
outgoing-degree and listed-good-prefix arrays required by the answer
decoder. This module connects that producer to the complete all-word
answer machine, starting with unfilled arrays of the specified extents.
The physical HZ answer tape is preserved during graph preprocessing.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RationalSizeBounds
open MarketLocalCountExpr LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The exact instruction allowance of graph and market-block table
preparation, named so it can be added to the answer-machine allowance. -/
def graphMarketTablesAllowance : ℕ :=
  (((12 * (n * n) + 10) +
    (2 + ((17 * n + 19) * n + 6) +
      2 + (12 * n + 6)) +
    (4 + (28 * (n * n) + 6) +
      4 + (12 * (n * n) + 6)) +
    (2 + ((17 * n + 19) * n + 6) +
      2 + (12 * n + 6))) +
    (((6 + (2 + (buyerCountExpr s).size +
      (goodCountExpr s).size) + 14) * n + 6) +
      (2 + (12 * n + 6) + (16 * n + 11) +
        4 + (12 * (n + 1) + 6)) +
      (2 + (12 * n + 6) + (16 * n + 11) +
        4 + (12 * (n + 1) + 6))))

/-- First fill graph and market block tables, then parse and decode the
physical HZ answer tape. -/
def graphToHZAnswerRAM : Com :=
  .seq (s.prepareGraphMarketTables)
    (s.totalHZAnswerReductionRAM G hG)

/-- Exact all-word graph-to-answer machine run under one common finite
word bound. This is the concrete answer side of the manuscript's reduction.
The source graph starts as a dense adjacency array; the market and answer
arrays initially need only their declared extents. -/
theorem graphToHZAnswerRAM_spec
    (B : ℕ) (bits : List Bool)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hB : 1 < B)
    (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B)
    (hparserB : 2 ^ (bits.length + 1) < B)
    (hB₀ :
      2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B)
    (hB₁ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hB₂ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hlowerN : s.lowerEndpoint.num.natAbs < B)
    (hlowerD : s.lowerEndpoint.den < B)
    (hscaleN : (2 * (s.k : ℚ)).num.natAbs < B)
    (hscaleD : (2 * (s.k : ℚ)).den < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        (σ.arrs "graph.original").length = n * n ∧
        (σ.arrs "graph.transpose").length = n * n ∧
        (σ.arrs "graph.degree").length = n ∧
        (σ.arrs "graph.outdegree").length = n ∧
        (σ.arrs "graph.indegree").length = n ∧
        (σ.arrs "market.buyerLocal").length = n ∧
        (σ.arrs "market.goodLocal").length = n ∧
        (σ.arrs "market.local").length = n ∧
        (σ.arrs "market.prefix").length = n + 1 ∧
        (σ.arrs "market.buyerPrefix").length = n + 1 ∧
        (σ.arrs "market.goodPrefix").length = n + 1 ∧
        σ.vars "market.count" = n ∧
        σ.arrs "hz.price.s" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.n" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.d" =
          List.replicate (s.marketSize G) 0 ∧
        (σ.arrs "hz.highBases").length = n ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (s.graphMarketTablesAllowance (n := n) +
        s.hzAnswerInstructionAllowance G bits) := by
  intro σ ⟨hn, hedge, horiginalLen,
    htransposeLen, hdegreeLen, houtLen,
    hinLen, hbuyerLen, hgoodLen,
    hscratchLen, hprefixLen,
    hbuyerPrefixLen, hgoodPrefixLen,
    hcount, hpriceS, hpriceN, hpriceD,
    hhighLen, hinp, hbounded⟩
  obtain ⟨υ, hprep, _, hdegreeυ, _, _, _, _,
    hgoodPrefixυ, _, hinpυ, houtυ⟩ :=
    s.prepareGraphMarketTables_spec G hG B
      hGraphB hB3 hUniform hmarketB σ
      ⟨hn, hedge, horiginalLen,
        htransposeLen, hdegreeLen, houtLen,
        hinLen, hbuyerLen, hgoodLen,
        hscratchLen, hprefixLen,
        hbuyerPrefixLen, hgoodPrefixLen,
        hcount⟩
  have hPrepWrites : s.prepareGraphMarketTables.warrs =
      claimThreeReleaseScale.prepareGraphMarketTables.warrs := rfl
  have hpriceSυ : υ.arrs "hz.price.s" =
      List.replicate (s.marketSize G) 0 := by
    rw [hprep.frame_arr "hz.price.s" (by rw [hPrepWrites]; decide)]
    exact hpriceS
  have hpriceNυ : υ.arrs "hz.price.n" =
      List.replicate (s.marketSize G) 0 := by
    rw [hprep.frame_arr "hz.price.n" (by rw [hPrepWrites]; decide)]
    exact hpriceN
  have hpriceDυ : υ.arrs "hz.price.d" =
      List.replicate (s.marketSize G) 0 := by
    rw [hprep.frame_arr "hz.price.d" (by rw [hPrepWrites]; decide)]
    exact hpriceD
  have hhighLenυ : (υ.arrs "hz.highBases").length = n := by
    rw [hprep.frame_arr "hz.highBases" (by rw [hPrepWrites]; decide)]
    exact hhighLen
  have hboundedυ : υ.InpBounded B :=
    hprep.inpBounded hbounded
  obtain ⟨τ, hanswer, houtτ⟩ :=
    s.totalHZAnswerReductionRAM_spec G hG
      B bits hB hnB hmarketB hparserB
      hB₀ hB₁ hB₂ hlowerN hlowerD
      hscaleN hscaleD υ
      ⟨hpriceSυ, hpriceNυ, hpriceDυ,
        hhighLenυ, hdegreeυ,
        hgoodPrefixυ, hinpυ.trans hinp,
        hboundedυ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [graphToHZAnswerRAM,
      graphMarketTablesAllowance,
      hzAnswerInstructionAllowance] using
      hprep.seq hanswer
  · simpa only [houtυ] using houtτ

/-- One finite word bound also covers the graph table producer. -/
def hzGraphAnswerWordBound (bits : List Bool) : ℕ :=
  s.hzAnswerWordBound G bits +
    (n * n + n + 1) + uniformCountBound s + 64

/-- The graph-to-answer machine has a concrete common word bound and
exact all-word output semantics. -/
theorem graphToHZAnswerRAM_polynomial_spec
    (bits : List Bool) :
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        (σ.arrs "graph.original").length = n * n ∧
        (σ.arrs "graph.transpose").length = n * n ∧
        (σ.arrs "graph.degree").length = n ∧
        (σ.arrs "graph.outdegree").length = n ∧
        (σ.arrs "graph.indegree").length = n ∧
        (σ.arrs "market.buyerLocal").length = n ∧
        (σ.arrs "market.goodLocal").length = n ∧
        (σ.arrs "market.local").length = n ∧
        (σ.arrs "market.prefix").length = n + 1 ∧
        (σ.arrs "market.buyerPrefix").length = n + 1 ∧
        (σ.arrs "market.goodPrefix").length = n + 1 ∧
        σ.vars "market.count" = n ∧
        σ.arrs "hz.price.s" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.n" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.d" =
          List.replicate (s.marketSize G) 0 ∧
        (σ.arrs "hz.highBases").length = n ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (s.graphMarketTablesAllowance (n := n) +
        s.hzAnswerInstructionAllowance G bits) := by
  let B := s.hzGraphAnswerWordBound G bits
  rcases s.hzAnswerWordBound_conditions G bits with
    ⟨hB, hnB, hmarketB, hparserB,
      hB₀, hB₁, hB₂, hlowerN, hlowerD,
      hscaleN, hscaleD⟩
  have hGraphB : n * n + n + 1 < B := by
    dsimp [B, hzGraphAnswerWordBound]
    omega
  have hB3 : 3 < B := by
    dsimp [B, hzGraphAnswerWordBound]
    omega
  have hUniform : uniformCountBound s ≤ B := by
    dsimp [B, hzGraphAnswerWordBound]
    omega
  apply s.graphToHZAnswerRAM_spec G hG B bits
    hGraphB hB3 hUniform
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)
    (by dsimp [B, hzGraphAnswerWordBound]; omega)

/-- The common word bound for graph preparation and answer decoding has
binary length polynomial in the public graph size and answer length. -/
theorem hzGraphAnswerWordBound_size_le (bits : List Bool) :
    Nat.size (s.hzGraphAnswerWordBound G bits) ≤
      Nat.size (s.hzAnswerWordBound G bits) +
      3 * Nat.size n +
      Nat.size (uniformCountBound s) + 20 := by
  have hmul := size_mul_le n n
  have h₁ := size_add_le (n * n) n
  have h₂ := size_add_le (n * n + n) 1
  have h₃ := size_add_le
    (s.hzAnswerWordBound G bits)
    (n * n + n + 1)
  have h₄ := size_add_le
    (s.hzAnswerWordBound G bits +
      (n * n + n + 1)) (uniformCountBound s)
  have h₅ := size_add_le
    (s.hzAnswerWordBound G bits +
      (n * n + n + 1) + uniformCountBound s) 64
  have h1size : Nat.size 1 = 1 := by decide
  have h64size : Nat.size 64 = 7 := by decide
  dsimp [hzGraphAnswerWordBound]
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
