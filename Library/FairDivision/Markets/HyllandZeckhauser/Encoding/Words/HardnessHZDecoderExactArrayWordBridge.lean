import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphAnswerCompositionRAM
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOffsetHZWordReduction

/-!
# Exact FE HZ answer array and word semantics

The price list stored by the accepted record reader is the public
price-only parser's vector.  The graph-preprocessing plus answer RAM emits
exactly the sequential high-block decoder on every HZ answer word.  The
last theorem connects that physical output word to the mathematical
threshold solution relation, with the manuscript's local market price
implication kept as an explicit hypothesis.  Source staged under the
no-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZEntryTrace HZPriceOnlyRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The accepted trace's rational symbol list is exactly the finite
array representation of the price function used by the public decoder. -/
theorem acceptedTrace_priceArray_exact
    (bits : List Bool) (trace : PriceTrace)
    (htrace : decodeHZPriceTrace (s.marketSize G) bits =
      some trace) (σ : Env)
    (hrep : Represents "hz.price"
      (trace.priceSymbols.map decodeRationalSymbolsDirect) σ) :
    Represents "hz.price"
      (List.ofFn (priceFunctionFromTrace trace
        (s.marketSize G))) σ ∧
    decodeHZPricesOnly (s.marketSize G) bits =
      some (priceFunctionFromTrace trace
        (s.marketSize G)) := by
  obtain ⟨_, _, hlen⟩ :=
    decodeHZPriceTrace_shape (s.marketSize G) bits
      trace htrace
  have hlength :
      (trace.priceSymbols.map
        decodeRationalSymbolsDirect).length =
          s.marketSize G := by simpa using hlen
  constructor
  · have hprices : List.ofFn (priceFunctionFromTrace trace (s.marketSize G)) =
        trace.priceSymbols.map decodeRationalSymbolsDirect :=
      ofFn_getD_eq _ hlength
    rwa [hprices]
  · exact acceptedPriceTrace_publicParser (s.marketSize G) bits trace htrace

/-- The complete source graph and HZ answer tape preparation contract.
The dense source edge array is consumed by `graphToHZAnswerRAM`; the
remaining arrays are allocated with the required lengths. -/
def GraphAnswerInitialState
    (bits : List Bool) (B : ℕ) (σ : Env) : Prop :=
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
  σ.InpBounded B

/-- The complete graph-to-answer RAM emits the *sequential* price-block
answer map, for accepted and malformed HZ answer words alike. -/
theorem graphToHZAnswerRAM_scan_spec
    (bits : List Bool) :
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          ((s.scanThresholdAnswerOfHZWord G hG bits).getD []))
      (s.graphMarketTablesAllowance (n := n) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  intro σ hpre
  obtain ⟨τ, hrun, hout⟩ := s.graphToHZAnswerRAM_polynomial_spec G hG bits σ hpre
  refine ⟨τ, hrun, ?_⟩
  simpa only [s.offsetHZToThresholdAnswerWord_eq_scan G hG bits] using hout

/-- If the complete price record is malformed, the physical machine
emits no additional output words. -/
theorem graphToHZAnswerRAM_rejects_malformed
    (bits : List Bool) (B : ℕ) (σ τ : Env)
    (hbad : decodeHZPricesOnly (s.marketSize G) bits = none)
    (hout : τ.out = σ.out ++ bitWords
      ((s.scanThresholdAnswerOfHZWord G hG bits).getD [])) :
    τ.out = σ.out := by
  have hscan : s.scanThresholdAnswerOfHZWord G hG bits = none := by
    simp [scanThresholdAnswerOfHZWord, hbad]
  simpa [hscan, bitWords] using hout

/-- For an accepted price trace, the physical machine's output suffix
is exactly the public rational encoding of the 32-minimum-per-vertex
threshold answer. -/
theorem graphToHZAnswerRAM_accepted_word
    (bits : List Bool) (trace : PriceTrace)
    (htrace : decodeHZPriceTrace (s.marketSize G) bits =
      some trace) (σ τ : Env)
    (hout : τ.out = σ.out ++ bitWords
      ((s.scanThresholdAnswerOfHZWord G hG bits).getD [])) :
    τ.out = σ.out ++ bitWords
      (thresholdAnswerBits
        (s.decodeThresholdOffsetRat G hG
          (priceFunctionFromTrace trace
            (s.marketSize G)))) := by
  let p := priceFunctionFromTrace trace (s.marketSize G)
  have hprice : decodeHZPricesOnly (s.marketSize G) bits = some p :=
    acceptedPriceTrace_publicParser (s.marketSize G) bits trace htrace
  have hscan : s.scanThresholdAnswerOfHZWord G hG bits =
      some (s.scanThresholdAnswerBits G hG p) := by
    unfold scanThresholdAnswerOfHZWord
    rw [hprice]
    rfl
  rw [hscan] at hout
  simpa only [Option.getD_some, s.scanThresholdAnswerBits_eq G hG p] using hout

/-- All-word RAM execution on a malformed price record leaves the
output tape unchanged, with the same polynomial allowance as the
complete parser. -/
theorem graphToHZAnswerRAM_malformed_spec
    (bits : List Bool)
    (hbad : decodeHZPricesOnly (s.marketSize G) bits = none) :
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ => τ.out = σ.out)
      (s.graphMarketTablesAllowance (n := n) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  have hspec := s.graphToHZAnswerRAM_scan_spec G hG bits
  intro σ hpre
  obtain ⟨τ, hrun, hout⟩ := hspec σ hpre
  exact ⟨τ, hrun,
    s.graphToHZAnswerRAM_rejects_malformed G hG
      bits (s.hzGraphAnswerWordBound G bits) σ τ hbad hout⟩

/-- On any complete accepted HZ record, the physical machine appends
exactly the public rational threshold-answer word computed from the
parsed price vector. -/
theorem graphToHZAnswerRAM_accepted_spec
    (bits : List Bool) (trace : PriceTrace)
    (htrace : decodeHZPriceTrace (s.marketSize G) bits =
      some trace) :
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdAnswerBits
            (s.decodeThresholdOffsetRat G hG
              (priceFunctionFromTrace trace
                (s.marketSize G)))))
      (s.graphMarketTablesAllowance (n := n) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  have hspec := s.graphToHZAnswerRAM_scan_spec G hG bits
  intro σ hpre
  obtain ⟨τ, hrun, hout⟩ := hspec σ hpre
  exact ⟨τ, hrun,
    s.graphToHZAnswerRAM_accepted_word G hG
      bits trace htrace σ τ hout⟩

/-- The physical graph-answer decoder's output suffix is a valid
threshold solution whenever the HZ answer satisfies the source relation
and the manuscript's local price implication holds. -/
theorem graphToHZAnswerRAM_solution_spec
    (bits : List Bool) (ζ : ℚ)
    (haccepted : restrictedHZThreeValueWordRelation ζ
      (thresholdGraphWordToOffsetHZMarketWord s
        (thresholdGraphBits G)) bits)
    (hlocal : ∀ (x : Fin (s.marketSize G) →
        Fin (s.marketSize G) → ℚ)
      (p : Fin (s.marketSize G) → ℚ),
      IsRestrictedApproxHZRational (ζ : ℝ)
        (s.marketValueFin G hG) x p →
      ∀ v : Fin n,
        s.LocalThresholdImplications G hG
          (thresholdTolerance : ℝ)
          (fun g => (p g : ℝ)) v) :
    let B := s.hzGraphAnswerWordBound G bits
    Spec B
      (s.GraphAnswerInitialState G bits B)
      (s.graphToHZAnswerRAM G hG)
      (fun σ τ =>
        ∃ answer : List Bool,
          τ.out = σ.out ++ bitWords answer ∧
          thresholdWordRelation (thresholdGraphBits G)
            answer)
      (s.graphMarketTablesAllowance (n := n) +
        s.hzAnswerInstructionAllowance G bits) := by
  dsimp only
  have hrun := s.graphToHZAnswerRAM_polynomial_spec G hG bits
  have hsolution := offsetHZToThresholdAnswerWord_sound
    s G hG ζ bits haccepted hlocal
  intro σ hpre
  obtain ⟨τ, hr, hout⟩ := hrun σ
    (by simpa only [GraphAnswerInitialState] using hpre)
  refine ⟨τ, hr, ?_⟩
  exact ⟨offsetHZToThresholdAnswerWord s
    (thresholdGraphBits G, bits), hout, hsolution⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
