import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorPhysicalRAM
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.RestrictedImpOutputBound
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEPolynomial
import Lax109476Proofs.RamRationalArrays

/-!
# Input and output words of the physical FE preprocessor fit its RAM base

The physical length word, header words, and canonical rational fields
fit the explicit base. The output bound follows from the bounded
execution theorem itself: every IMP+ write checks its word. These are
the word-content parts of the restricted RAM-to-Turing simulation.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- The physical valuation input, including its length prefix, has no
word at or above the explicit RAM base. -/
theorem fixedAgentFullPreprocessor_input_words_bounded
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    ∀ u ∈ fixedAgentValuationPhysicalTape v,
      u < fixedAgentFullPreprocessorBase v := by
  let L := rationalTableInputBits v
  let M := fixedAgentProductScaleM L
  let B := fixedAgentFullPreprocessorBase v
  let xs := List.ofFn (fixedAgentFlatRationalValues v)
  have hNumeric := fixedAgentFullPreprocessorBase_numeric v
  have hLength :
      (fixedAgentValuationWordTape v).length < B := by
    rw [fixedAgentValuationWordTape_length]
    dsimp [B, fixedAgentFullPreprocessorBase]
    omega
  have hSign : ∀ q ∈ xs, rationalSign q < B := by
    intro q _
    exact (rationalSign_le_one q).trans_lt hNumeric.1
  have hNum : ∀ q ∈ xs, q.num.natAbs < B := by
    intro q hq
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    exact (fixedAgentFlatRational_height_le_inputBits
      v L le_rfl t).1.trans_lt hNumeric.2.1
  have hDen : ∀ q ∈ xs, q.den < B := by
    intro q hq
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
    exact (fixedAgentFlatRational_height_le_inputBits
      v L le_rfl t).2.trans_lt hNumeric.2.1
  intro u hu
  simp only [fixedAgentValuationPhysicalTape,
    List.mem_cons] at hu
  rcases hu with hFirst | hRest
  · subst u
    simpa using hLength
  · change u ∈ [m, xs.length] ++ xs.map rationalSign ++
      xs.map (fun q => q.num.natAbs) ++ xs.map (fun q => q.den) at hRest
    have hXsLength : xs.length = n * m := by simp [xs]
    -- Keep the mapped rational witness intact: unrestricted simp also
    -- expands membership in ofFn into a finite-index existential.
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, hXsLength, or_assoc] at hRest
    rcases hRest with h | h | h | h | h
    · subst u
      exact hNumeric.2.2.1
    · subst u
      exact hNumeric.2.2.2.1
    · obtain ⟨q, hq, rfl⟩ := h
      exact hSign q hq
    · obtain ⟨q, hq, rfl⟩ := h
      exact hNum q hq
    · obtain ⟨q, hq, rfl⟩ := h
      exact hDen q hq

/-- The exact output words are bounded by the same base because the
source execution contains only bounded IMP+ writes. -/
theorem fixedAgentFullPreprocessor_output_words_bounded
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) :
    ∀ u ∈ sparseFEOrdinaryWordTape
      (fixedAgentProductCenter v)
      (fixedAgentEtaQ n m
        (rationalTableValueBound
          (fixedAgentProductScaledValues v))),
      u < fixedAgentFullPreprocessorBase v := by
  let B := fixedAgentFullPreprocessorBase v
  let σ := initEnv (fixedAgentPreprocessorExtent (n * m))
    (fixedAgentValuationPhysicalTape v)
  obtain ⟨τ, hRun, hOutput, _⟩ :=
    (fixedAgentFullPhysicalPreprocessor_spec hn v) σ rfl
  have hInitialOut : σ.out = [] := by
    simp [σ, initEnv]
  have hWords := sparseFE_run_output_bounded hRun hInitialOut
  simpa [hOutput] using hWords

end FairDivision.FE
