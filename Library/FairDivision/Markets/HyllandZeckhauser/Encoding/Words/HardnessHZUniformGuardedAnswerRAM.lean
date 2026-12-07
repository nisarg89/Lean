import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerReductionBridge
import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUniformGuardedRecordRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetVertexUniformRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerGuardRAM

/-!
# Fixed-command all-word HZ answer transformation for FE Section 4

The fixed guarded reader validates the full HZ answer record and stores prices.
The final guard emits the 32-price-block threshold decoder only for a
complete record. Every malformed entry and every trailing bit produces the
empty default word of the total Section 4 reduction. This theorem assumes
the graph-derived high-block bases and four rational constants have been
initialized.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM HZEntryTrace HZPriceOnlyRAM
open HZUniformGuardedRecordRAM HZAnswerGuardRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Uniformly execute the validated HZ record parser and, on acceptance,
the complete vertex-coordinate writer. -/
def uniformGuardedThresholdAnswerRAM : Com :=
  .seq (uniformGuardedReadHZPrices)
    (guardedAnswerOutput
      (uniformEmitAllThresholdVertices s))

/-- On every Boolean HZ answer word, the machine writes exactly the total
Section 4 reduction's answer, including the empty word on malformed input.
The allowance counts complete parsing, normalization, and all 32-price
vertex scans. -/
theorem uniformGuardedThresholdAnswerRAM_spec
    (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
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
    (hA : s.marketSize G < B)
    («hA²» : s.marketSize G * s.marketSize G < B)
    (hnB : n < B) :
    Spec B
      (fun σ =>
        Represents "hz.price"
          (List.replicate (s.marketSize G) 0) σ ∧
        σ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        CoordinateConstants s σ ∧
        σ.vars "answer.count" = n ∧
        σ.vars "hz.price.count" = s.marketSize G ∧
        σ.vars "hz.alloc.count" =
          s.marketSize G * s.marketSize G ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (uniformGuardedThresholdAnswerRAM s)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (500 * bits.length +
        500 * (s.marketSize G * s.marketSize G +
          s.marketSize G) + 100 +
        ((s.vertexInstructionBudget
          (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
        20) := by
  let A := s.marketSize G
  let M := s.hzAnswerMachineHeight bits
  have hsmall : 1 < B := by omega
  intro σ ⟨hrep, hbases, hconst, hcount,
    hpriceCount, hallocCount,
    hinp, hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hrecord, hrecordResult, houtυ⟩ :=
    uniformGuardedReadHZPrices_spec B A bits
      hparserB hA «hA²» σ
      ⟨hrep, hpriceCount, hallocCount,
        hinp, hremaining, hvalid,
        hbounded⟩
  cases htrace : decodeHZPriceTrace A bits with
  | none =>
      have hbad :
          υ.vars "input.valid" = 0 ∨
          (υ.vars "input.valid" = 1 ∧
            0 < υ.vars "input.remaining" ∧
            υ.vars "input.remaining" < B) := by
        simpa [htrace] using hrecordResult
      obtain ⟨τ, hguard, houtτ⟩ :=
        guardedAnswerOutput_reject_spec
          B (uniformEmitAllThresholdVertices s)
          hsmall υ hbad
      have hrun : Run B
          (uniformGuardedThresholdAnswerRAM s)
          σ τ
          (500 * bits.length +
            500 * (A * A + A) + 100 +
            ((s.vertexInstructionBudget M + 4) * n + 6) +
            20) := by
        simpa [uniformGuardedThresholdAnswerRAM] using
          (hrecord.seq hguard).mono (by omega)
      have hdefault := s.malformed_answer_word_empty
        G bits htrace
      refine ⟨τ, hrun, ?_⟩
      change τ.out = σ.out ++ bitWords (offsetHZToThresholdAnswerWord s (thresholdGraphBits G, bits))
      rw [houtτ, houtυ, hdefault]
      simp [bitWords]
  | some trace =>
      have hcase :
          υ.vars "input.valid" = 1 ∧
          υ.vars "input.remaining" = 0 ∧
          υ.inp = [] ∧
          Represents "hz.price"
            (trace.priceSymbols.map
              decodeRationalSymbolsDirect) υ := by
        simpa [htrace] using hrecordResult
      let qs := trace.priceSymbols.map
        decodeRationalSymbolsDirect
      let p : Fin A → ℚ := fun g => qs.getD g.val 0
      obtain ⟨_, _, hpriceCount⟩ :=
        decodeHZPriceTrace_shape A bits trace htrace
      have hqsLength : qs.length = A := by
        simpa [qs] using hpriceCount
      have hlist : List.ofFn p = qs :=
        ofFn_getD_eq qs hqsLength
      have hrepPrice : Represents "hz.price"
          (List.ofFn p) υ := by
        simpa [hlist, qs] using hcase.2.2.2
      have hbasesυ : υ.arrs "hz.highBases" =
          s.highBlockBaseArray G := by
        rw [hrecord.frame_arr "hz.highBases"
          (by decide)]
        exact hbases
      have hconstυ : CoordinateConstants s υ := by
        rcases hconst with ⟨hl, hs, hz, ho⟩
        exact ⟨value_frame hrecord
          (by decide) (by decide) (by decide) hl,
          value_frame hrecord
            (by decide) (by decide) (by decide) hs,
          value_frame hrecord
            (by decide) (by decide) (by decide) hz,
          value_frame hrecord
            (by decide) (by decide) (by decide) ho⟩
      have hcountυ : υ.vars "answer.count" = n := by
        rw [hrecord.frame_var "answer.count"
          (by decide)]
        exact hcount
      have hMone : 1 ≤ M := by
        have hpow : 1 ≤ 2 ^ (bits.length + 1) := Nat.one_le_two_pow
        exact hpow.trans (by
          simp [M, hzAnswerMachineHeight])
      have hp : ∀ g : Fin A, Height (p g) M := by
        intro g
        have hi : g.val < qs.length := by
          simpa [hqsLength] using g.isLt
        have hmem : p g ∈ qs := by
          change qs.getD g.val (0 : ℚ) ∈ qs
          rw [List.getD_eq_getElem qs (0 : ℚ) (n := g.val) hi]
          exact List.getElem_mem hi
        have hheight := acceptedPriceTrace_height
          A bits trace htrace (p g) hmem
        exact height_mono (p g) hheight
          (by simp [M, hzAnswerMachineHeight])
      have hlower : Height s.lowerEndpoint M :=
        height_mono _ s.lowerEndpoint_height
          (by simp [M, hzAnswerMachineHeight])
      have hscale : Height (2 * (s.k : ℚ)) M := by
        have hnat : 2 * s.k ≤ M := by
          simp [M, hzAnswerMachineHeight]
        have h := height_nat (2 * s.k) M hnat hMone
        simpa [Nat.cast_mul] using h
      have hwriter := uniformEmitAllThresholdVertices_spec
        s G hG B M p hMone hB₀ hB₁ hB₂
        hA hnB hp hlower hscale
      obtain ⟨τ, hguard, houtτ, _⟩ :=
        guardedAnswerOutput_accept_spec
          B ((s.vertexInstructionBudget M + 4) * n + 6)
          (uniformEmitAllThresholdVertices s)
          _ _ hsmall hwriter
          υ ⟨⟨hrepPrice, hbasesυ, hconstυ,
            hcountυ⟩, hcase.1, hcase.2.1⟩
      have hrun : Run B
          (uniformGuardedThresholdAnswerRAM s)
          σ τ
          (500 * bits.length +
            500 * (A * A + A) + 100 +
            ((s.vertexInstructionBudget M + 4) * n + 6) +
            20) := by
        simpa [uniformGuardedThresholdAnswerRAM] using
          (hrecord.seq hguard).mono (by omega)
      have hmap := s.decodeThresholdAnswerRAM_publicMap
        G hG bits trace htrace
      have htotal :
          offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits) =
          s.scanThresholdAnswerBits G hG p := by
        rw [offsetHZToThresholdAnswerWord_on_canonical
          s G hG, hmap]
        rfl
      refine ⟨τ, hrun, ?_⟩
      change τ.out = σ.out ++ bitWords (offsetHZToThresholdAnswerWord s (thresholdGraphBits G, bits))
      rw [houtτ, houtυ, htotal,
        s.scanThresholdAnswerBits_eq G hG p]

end ThresholdMarketScale
end FairDivision.FE.Hardness
