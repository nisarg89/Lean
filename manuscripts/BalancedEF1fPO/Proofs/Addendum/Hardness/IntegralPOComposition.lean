import BalancedEF1fPO.Proofs.Addendum.Hardness.IntegralPOTransfer
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleSourceTM2
import Algorithms.Complexity.BooleanCircuits.HardnessPublicSourceAnswerFrameFP
import GameTheoryComplexity.Backend.SearchReduction

/-! A literal reduction through the canonical restricted-HZ source and the
shared robust fractional answer machine. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Hardness.IntegralPO

open FairDivision.FE FairDivision.FE.Hardness FairDivision.Optimization
open Complexity GameTheory.Complexity.Backend

set_option maxHeartbeats 2000000 in
/-- Given a canonical restricted-HZ producer, every accepted integral owner
word is processed by the valuation republisher, histogram, and actual LP decoder. -/
noncomputable def promisedReduction {R : List Bool → List Bool → Prop} {ζ : ℚ}
    (hζ : 0 < ζ) (chores : Bool)
    (old : SearchReduction R (restrictedHZThreeValueWordRelation ζ))
    (hCanonical : ∀ input, ∃ (n : ℕ) (u : Fin n → Fin n → ℚ),
      old.instanceMap input = rationalInstanceBits u ∧ RestrictedHZThreeValuePromise u)
    (hAlphabet : ∀ {n : ℕ} (u : Fin n → Fin n → ℚ), RestrictedHZThreeValuePromise u →
      integralPOValid chores (expandedRationalInterpolation ζ) (error ζ)
        (rationalInstanceBits (signedTable chores ζ u)))
    (recover : List Bool → List Bool) (hRecoverFP : recover ∈ FP)
    (hRecover : ∀ {n : ℕ} (u : Fin n → Fin n → ℚ), RestrictedHZThreeValuePromise u →
      ∀ x : Fin (expandedFixedAgentCount ζ n) → Fin (expandedFixedAgentCount ζ n) → ℚ,
        IsPolynomialExpandedRobustAllocation (expandedRationalDimension ζ)
          (expandedRationalInterpolation ζ) (expandedRationalCopyCoefficient ζ) n
          (fun i g => (u i g : ℝ)) (ζ : ℝ) (fun i g => (x i g : ℝ)) →
        IsRestrictedHZAnswerWordFor ζ u (recover (offsetHZAnswerPairBits
          (rationalInstanceBits u, rationalInstanceBits x)))) :
    SearchReduction R (integralPORelation chores (expandedRationalInterpolation ζ) (error ζ)) := by
  let promised : List Bool → List Bool → Prop := fun input answer =>
    ∀ (n : ℕ) (u : Fin n → Fin n → ℚ), input = rationalInstanceBits u →
      RestrictedHZThreeValuePromise u → restrictedHZThreeValueWordRelation ζ input answer
  let before : SearchReduction R promised := {
    instanceMap := old.instanceMap
    instanceMap_mem_FP := old.instanceMap_mem_FP
    decode := old.decode
    decode_mem_FPn := old.decode_mem_FPn
    sound := fun input answer hs => by
      obtain ⟨n, u, hWord, hP⟩ := hCanonical input
      exact old.sound input answer (hs n u hWord hP) }
  let source : List Bool → List Bool := DivisibleSourceTM2.sourceBits chores ζ
  have hSource : source ∈ FP := DivisibleSourceTM2.source_mem_FP chores ζ
  let hist : List Bool → List Bool := fun z => histogramBits ζ (pair (source (pairFst z)) (pairSnd z))
  have hHist : hist ∈ FP := mem_FP_comp (g := histogramBits ζ)
    (mem_FP_pair (mem_FP_comp Cobham.fstBlock_mem_FP hSource) Cobham.sndBlock_mem_FP)
    (histogram_mem_FP ζ)
  let prepared : List Bool → List Bool := fun z =>
    PublicAnswerPairFP.withSource id (pair (pairFst z) (hist z))
  have hPrepared : prepared ∈ FP := mem_FP_comp (g := PublicAnswerPairFP.withSource id)
    (mem_FP_pair Cobham.fstBlock_mem_FP hHist)
    (PublicAnswerPairFP.withSource_mem_FP id_mem_FP)
  apply before.trans
  refine { instanceMap := replicateBits ζ ∘ source
           instanceMap_mem_FP := mem_FP_comp hSource (replicate_mem_FP ζ)
           decode := fun v => recover (prepared (pair (v 0) (v 1)))
           decode_mem_FPn := PublicAnswerPairFP.paired_mem_FPn (f := recover ∘ prepared)
             (mem_FP_comp hPrepared hRecoverFP)
           sound := ?_ }
  intro input answer hOut n u hWord hP
  let a : DivisibleSourceTM2.Input := ⟨n, u, hP.2.1⟩
  let v := signedTable chores ζ u
  have hn := expandedFixedAgentCount_pos ζ hP.1
  have hSourceWord : source input = rationalInstanceBits v := by
    rw [hWord]
    have h := DivisibleSourceTM2.source_on_canonical chores ζ a
    cases chores <;>
      simpa only [source, DivisibleSourceTM2.inputBits, DivisibleSourceTM2.outputBits,
        DivisibleSourceTM2.goodsBits, DivisibleSourceTM2.choresBits, a, v, signedTable,
        Bool.false_eq_true, if_false, if_true] using h
  change integralPORelation chores (expandedRationalInterpolation ζ) (error ζ)
    (replicateBits ζ (source input)) answer at hOut
  rw [hSourceWord, replicate_on_table ζ hn v] at hOut
  have hValid := copy_valid (Q := quota ζ (expandedFixedAgentCount ζ n))
    hn v chores (expandedRationalInterpolation ζ) (error ζ) (hAlphabet u hP)
  have hAccepted := (PromiseTotalization.on_valid hValid).mp hOut
  obtain ⟨A, hOwner, hPO, hFair⟩ := answer_on_table (Q := quota ζ (expandedFixedAgentCount ζ n))
    hn (copyTable v) chores (error ζ) answer hAccepted
  let B := SpernerExactToIntegralHardness.copied A
  let x := ReplicatedRationalCounts.allocation B
  have hRobust := aggregate_robust hζ u hP chores B hPO hFair
  have hDecode : prepared (pair input answer) =
      offsetHZAnswerPairBits (rationalInstanceBits u, rationalInstanceBits x) := by
    simp only [prepared, hist, PublicAnswerPairFP.withSource_on_pair, id_eq, pairFst_pair, pairSnd_pair]
    rw [hSourceWord, hOwner, histogram_on_owner ζ hn v A, hWord]
  change restrictedHZThreeValueWordRelation ζ input (recover (prepared (pair input answer)))
  refine ⟨n, u, ?_, hP, ?_⟩
  · rw [hWord]
    simpa using decodeRationalInstancePrefix_append u []
  · rw [hDecode]
    exact hRecover u hP x hRobust

end FairDivision.FE.MixedManna.Hardness.IntegralPO
