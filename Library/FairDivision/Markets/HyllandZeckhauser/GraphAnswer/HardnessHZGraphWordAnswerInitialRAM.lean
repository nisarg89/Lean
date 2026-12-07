import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerCompositionRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketInitialWorkspace
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerPolynomialBound
import Mathlib.Tactic

/-!
# Canonical initial memory for the graph-word HZ answer machine

The public graph-word preprocessor and all-word answer decoder run from
one concrete zeroed environment. The market-writer workspace is reused;
only the three HZ price arrays and the high-base array are added. One
finite bound dominates the graph header, both input frames, all market
array indices, and the rational decoder's arithmetic bounds.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGraphWordPreprocessorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open ThresholdMarketScale MarketLocalCountExpr

/-- The outer physical tape has the public graph bits followed by one
length-prefixed Boolean HZ answer word. -/
def graphHZPhysicalPayload
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) : List ℕ :=
  bitWords (thresholdGraphBits G) ++
    (bits.length :: bitWords bits)

/-- Market allocations plus the fixed decoder's four arrays. -/
def graphHZAnswerExt
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (a : String) : ℕ :=
  if a = "hz.price.s" ∨ a = "hz.price.n" ∨
      a = "hz.price.d" then s.marketSize G
  else if a = "hz.highBases" then n
  else s.marketWriterExt G a

/-- This bound need not be numerically small: its binary length is what
enters the later machine-time transfer. -/
def graphHZAnswerWordBound
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) : ℕ :=
  s.marketWriterWordBound G +
    s.hzAnswerWordBound G bits +
    (graphHZPhysicalPayload G bits).length + 10

/-- All numeric side conditions of the graph-and-answer RAM theorem
follow from the single chosen word bound. -/
theorem graphHZAnswerWordBound_conditions
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) :
    let B := graphHZAnswerWordBound s G hG bits
    2 ^ (Nat.size n + 1) < B ∧
    n * n + n + 1 < B ∧
    uniformCountBound s ≤ B ∧
    s.marketSize G < B ∧
    s.marketSize G * s.marketSize G < B ∧
    2 ^ (bits.length + 1) < B ∧
    2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B ∧
    2 * (2 * (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
    2 * (2 * (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
    s.lowerEndpoint.num.natAbs < B ∧
    s.lowerEndpoint.den < B ∧
    (2 * (s.k : ℚ)).num.natAbs < B ∧
    (2 * (s.k : ℚ)).den < B ∧
    (graphHZPhysicalPayload G bits).length < B ∧
    bits.length < B := by
  let M := s.marketWriterWordBound G
  let H := s.hzAnswerWordBound G bits
  let X := (graphHZPhysicalPayload G bits).length
  rcases s.marketWriterWordBound_fits G with ⟨hbin, hgraph, _, huniform, hmarket, hmarketSquare, _⟩
  rcases s.hzAnswerWordBound_conditions G bits with
    ⟨_, _, _, hparser, hB₀, hB₁, hB₂, hlowerN, hlowerD, hscaleN, hscaleD⟩
  have hanswerLength : bits.length < X := by
    simp [X, graphHZPhysicalPayload, bitWords] <;> omega
  let B := graphHZAnswerWordBound s G hG bits
  have hM : M ≤ B := by change M ≤ M + H + X + 10; omega
  have hH : H ≤ B := by change H ≤ M + H + X + 10; omega
  have hX : X < B := by change X < M + H + X + 10; omega
  exact ⟨hbin.trans_le hM, hgraph.trans_le hM, huniform.trans hM, hmarket.trans_le hM,
    hmarketSquare.trans_le hM, hparser.trans_le hH, hB₀.trans_le hH, hB₁.trans_le hH,
    hB₂.trans_le hH, hlowerN.trans_le hH, hlowerD.trans_le hH, hscaleN.trans_le hH,
    hscaleD.trans_le hH, hX, hanswerLength.trans hX⟩

/-- The outer physical word is bounded at the chosen RAM word limit. -/
theorem graphHZInitialInput_bounded
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) :
    let B := graphHZAnswerWordBound s G hG bits
    (initEnv (graphHZAnswerExt s G)
      ((graphHZPhysicalPayload G bits).length ::
        graphHZPhysicalPayload G bits)).InpBounded B := by
  let B := graphHZAnswerWordBound s G hG bits
  rcases graphHZAnswerWordBound_conditions
      s G hG bits with
    ⟨_, hgraphBound, _, _, _, _, _, _, _,
      _, _, _, _, hlen, hanswerLen⟩
  have hB : 1 < B := by omega
  change ∀ v ∈ (graphHZPhysicalPayload G bits).length :: graphHZPhysicalPayload G bits, v < B
  intro v hv
  simp only [List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact hlen
  rcases List.mem_append.mp hv with hgraph | hanswer
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hgraph
    cases b
    · exact (by decide : 0 < 1).trans hB
    · exact hB
  · rcases List.mem_cons.mp hanswer with rfl | hbit
    · exact hanswerLen
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbit
      cases b
      · exact (by decide : 0 < 1).trans hB
      · exact hB

/-- The reused market workspace remains exact after adding the HZ
arrays. Only array extents matter to the workspace predicate. -/
theorem graphHZInitialWorkspace
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) :
    let x := graphHZPhysicalPayload G bits
    s.GraphWordWorkspace G
      (initEnv (graphHZAnswerExt s G) (x.length :: x)) ∧
    (initEnv (graphHZAnswerExt s G)
      (x.length :: x)).arrs "hz.price.s" =
        List.replicate (s.marketSize G) 0 ∧
    (initEnv (graphHZAnswerExt s G)
      (x.length :: x)).arrs "hz.price.n" =
        List.replicate (s.marketSize G) 0 ∧
    (initEnv (graphHZAnswerExt s G)
      (x.length :: x)).arrs "hz.price.d" =
        List.replicate (s.marketSize G) 0 ∧
    ((initEnv (graphHZAnswerExt s G)
      (x.length :: x)).arrs "hz.highBases").length = n := by
  let x := graphHZPhysicalPayload G bits
  have hw := s.marketWriter_init_workspace G hG
    (bits.length :: bitWords bits)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [GraphWordWorkspace, MarketScratchCapacities,
      MarketGlobalArrayLengths, FlatDescriptorLengths,
      initEnv, graphHZAnswerExt,
      graphHZPhysicalPayload, x] using hw
  · simp [initEnv, graphHZAnswerExt]
  · simp [initEnv, graphHZAnswerExt]
  · simp [initEnv, graphHZAnswerExt]
  · simp [initEnv, graphHZAnswerExt]

/-- Fully concrete source-language run from a physical graph-plus-answer
tape. The output is exactly the public FE threshold decoder word. -/
theorem graphHZAnswer_initial_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (bits : List Bool) :
    let B := graphHZAnswerWordBound s G hG bits
    let x := graphHZPhysicalPayload G bits
    ∃ τ, Run B (physicalGraphHZAnswerReductionRAM s)
      (initEnv (graphHZAnswerExt s G)
        (x.length :: x)) τ
      ((3 + (((9 * (Nat.size n + 1) + 8) +
        (25 * Nat.size n + 22) + 2 + 4) +
        (12 * (n * n) + 6) + 2 +
        (graphMarketTablesCost s n +
          (12 * (n * n) + 10)) + 13)) +
        (((11 * s.marketSize G + 9) +
          (19 * n + 6) + 24) +
          (500 * bits.length +
            500 * (s.marketSize G * s.marketSize G +
              s.marketSize G) + 100 +
            ((s.vertexInstructionBudget
              (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
            20))) ∧
      τ.out = bitWords
        (offsetHZToThresholdAnswerWord s
          (thresholdGraphBits G, bits)) := by
  let B := graphHZAnswerWordBound s G hG bits
  let x := graphHZPhysicalPayload G bits
  rcases graphHZAnswerWordBound_conditions
      s G hG bits with
    ⟨hbinary, hgraph, huniform, hmarket,
      hmarketSquare, hparser, hB₀, hB₁,
      hB₂, hlowerN, hlowerD,
      hscaleN, hscaleD, _, _⟩
  rcases graphHZInitialWorkspace
      s G hG bits with
    ⟨hw, hps, hpn, hpd, hbase⟩
  let σ := initEnv (graphHZAnswerExt s G)
    (x.length :: x)
  obtain ⟨τ, hr, hout⟩ :=
    (physicalGraphHZAnswerReductionRAM_spec
      s G hG B bits hbinary hgraph
      huniform hmarket hmarketSquare
      hparser hB₀ hB₁ hB₂
      hlowerN hlowerD hscaleN hscaleD)
      σ ⟨rfl,
        graphHZInitialInput_bounded s G hG bits,
        hw, hps, hpn, hpd, hbase⟩
  exact ⟨τ, hr, by simpa [σ, initEnv] using hout⟩

end HZGraphWordPreprocessorRAM
end FairDivision.FE.Hardness
