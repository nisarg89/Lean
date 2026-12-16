import SantaClaus.Appendix.ProgramExact

/-! Proposition 2. Expected-time sampling and individual guarantees. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

/-- Explore shared edge labels lazily and exchange the two halves at a requested edge. -/
-- uses: sampleProgram_exact sampleProgram_fp runs_of_fp efficient_of_transducer
theorem reflectedTreeSampler : ∃ M, EfficientReflection M := by
  obtain ⟨M,A,b,hr⟩ := runs_of_fp sampleProgram_fp
  exact ⟨_,efficient_of_transducer (fun _ D => sampleProgram_exact D) hr⟩

-- endpoint
-- uses: reflectedTreeSampler reflectedHalf
theorem conditionalSymmetry : ∃ M, EfficientReflection M ∧
    ∀ I (D : RequestLaw I), D.fits → ∀ i B, 0 < D.prob i (· = B) →
      (D.prob i (· = B) : ℝ) / 2 ≤ requestEvent M I D (fun R a =>
        R i = B ∧ (∑ g ∈ B, I.v i g) ≤ 2 * util I a i) := by
  obtain ⟨M,h⟩ := reflectedTreeSampler
  refine ⟨M,h,fun I D hD i B hp => ?_⟩
  obtain ⟨C,d,hr⟩ := h
  exact reflectedHalf (hr I D hD).2 i B hp

end
end SantaClaus
