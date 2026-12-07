import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerToThresholdRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerInitRAM

/-!
# HZ answer decoder and the total Section 4 reduction

The typed reduction deliberately maps a malformed HZ answer to the empty
threshold word. The trace parser makes that default explicit. On accepted
words, the costed price and vertex program emits the same answer as the
total reduction. These are source-level and accepted-run statements; an
all-word RAM termination proof for malformed records remains separate.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZEntryTrace
open HZPriceTableRAM HZAllocationSkipRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The total, canonical-graph answer map written directly as a case split
on the exact stream trace. The `none` branch is the specified empty word. -/
def answerWordFromPriceTrace (bits : List Bool) : List Bool :=
  match decodeHZPriceTrace (s.marketSize G) bits with
  | none => []
  | some trace =>
      s.scanThresholdAnswerBits G hG
        (priceFunctionFromTrace trace (s.marketSize G))

/-- The explicit accepted/default split agrees with the Section 4 total
answer transformation on every Boolean HZ answer word. -/
theorem answerWordFromPriceTrace_eq_reduction
    (bits : List Bool) :
    s.answerWordFromPriceTrace G hG bits =
      offsetHZToThresholdAnswerWord s
        (thresholdGraphBits G, bits) := by
  cases htrace : decodeHZPriceTrace
      (s.marketSize G) bits with
  | none =>
      have hparser : decodeHZPricesOnly
          (s.marketSize G) bits = none := by
        have herase := decodeHZPriceTrace_erase
          (s.marketSize G) bits
        rw [htrace] at herase
        simpa using herase.symm
      rw [offsetHZToThresholdAnswerWord_on_canonical
        s G hG,
        ← s.scanThresholdAnswerOfHZWord_eq G hG bits]
      simp [answerWordFromPriceTrace, htrace,
        scanThresholdAnswerOfHZWord, hparser]
  | some trace =>
      have hpublic := s.decodeThresholdAnswerRAM_publicMap
        G hG bits trace htrace
      rw [offsetHZToThresholdAnswerWord_on_canonical
        s G hG, hpublic]
      simp [answerWordFromPriceTrace, htrace]

/-- A malformed rational HZ answer gives the empty default threshold word
in the final reduction. -/
theorem malformed_answer_word_empty
    (bits : List Bool)
    (htrace : decodeHZPriceTrace (s.marketSize G) bits = none) :
    offsetHZToThresholdAnswerWord s
      (thresholdGraphBits G, bits) = [] := by
  classical
  by_cases hG' : G.IsAdmissible
  · rw [← s.answerWordFromPriceTrace_eq_reduction G hG' bits]
    simp [answerWordFromPriceTrace, htrace]
  · have hgraph : decodeThresholdGraphPrefix (thresholdGraphBits G) =
        some ⟨n, (G, [])⟩ := by
      simpa only [List.append_nil] using
        (decodeThresholdGraphPrefix_append G [])
    simp [offsetHZToThresholdAnswerWord, hgraph, hG']

/-- The accepted RAM path emits the exact answer of the total Section 4
reduction, including the full rational bit code. The cost is the actual
entry scan and normalization account plus the full vertex budget. -/
theorem accepted_answer_run_reduction
    (B : ℕ) (bits : List Bool)
    (trace : PriceTrace)
    (htrace : decodeHZPriceTrace (s.marketSize G) bits =
      some trace)
    (hparserB : 2 ^ (bits.length + 1) < B)
    (hB₀ : 2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B)
    (hB₁ : 2 * (2 * (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hB₂ : 2 * (2 * (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hN : s.marketSize G < B) (hnB : n < B) :
    Spec B
      (fun σ =>
        Represents "hz.price"
          (List.replicate (s.marketSize G) 0) σ ∧
        σ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        CoordinateConstants s σ ∧
        σ.vars "answer.count" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (s.decodeThresholdAnswerRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (allocationSkipBudget trace.allocationSymbols +
        priceEntriesBudget trace.priceSymbols +
        ((s.vertexInstructionBudget
          (s.hzAnswerMachineHeight bits) + 4) * n + 6)) := by
  have hspec := s.decodeThresholdAnswerRAM_spec
    G hG B bits trace htrace hparserB
    hB₀ hB₁ hB₂ hN hnB
  have hmap := s.decodeThresholdAnswerRAM_publicMap
    G hG bits trace htrace
  have htotal : offsetHZToThresholdAnswerWord s
      (thresholdGraphBits G, bits) =
        s.scanThresholdAnswerBits G hG
          (priceFunctionFromTrace trace (s.marketSize G)) := by
    rw [offsetHZToThresholdAnswerWord_on_canonical
      s G hG, hmap]
    rfl
  simpa [htotal] using hspec

end ThresholdMarketScale
end FairDivision.FE.Hardness
