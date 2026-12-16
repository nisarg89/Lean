import SantaClaus.Hardness.BlindRace
import SantaClaus.Hardness.Effective
import SantaClaus.Hardness.ProbeEvidence

/-! Which Clique speedups survive when the factor has no computable cutoff. -/
noncomputable section
namespace SantaClaus
open Filter

-- endpoint
-- uses: Trial.fast_blind Trial.fixed_speedup Trial.verified_speedup Trial.builder scoreVerifier
theorem withoutCutoff (α : ℕ → ℝ) (h : Approx .agents α) (hs : Subpower α) :
    (∃ (M : Machine) (f : ℕ → ℝ), Tendsto (fun k : ℕ => f k / k) atTop (nhds 0) ∧
      ∀ G : CliqueInput, 2 ≤ G.k → G.k ≤ G.V →
        (∃ t, Decision M (cliqueBits G) (IsCliqueYes G) t) ∧
        (IsCliqueYes G → Runs M (cliqueBits G) [true] ((G.V : ℝ)^f G.k))) ∧
    (∀ η : ℝ, 0 < η → ∃ (M : Machine) (D : ℕ), ∀ G : CliqueInput, 2 ≤ G.k → G.k ≤ G.V →
      Decision M (cliqueBits G) (IsCliqueYes G) ((G.V : ℝ)^(η * G.k + D))) ∧
    (UpperCertificate α ∨ LogEvaluator α → CliqueFast) := by
  classical
  obtain ⟨B⟩ := Trial.builder
  have test := Trial.probe scoreVerifier h (Trial.basic_evidence α)
  refine ⟨?_,Trial.fixed_speedup B hs test,?_⟩
  · obtain ⟨M,f,_,hl,run⟩ := Trial.fast_blind B hs test
    refine ⟨M,f,hl,?_⟩
    intro G hk hg
    refine ⟨(run G hg).1,fun hy => ?_⟩
    simpa only [max_eq_right (hk.trans hg),decide_eq_true hy] using
      (run G hg).2 (.inl hy)
  · intro ev
    apply Trial.verified_speedup B hs
    apply Trial.probe scoreVerifier h
    exact ev.elim (Trial.upper_evidence h.1) (Trial.log_evidence h.1)

end SantaClaus
