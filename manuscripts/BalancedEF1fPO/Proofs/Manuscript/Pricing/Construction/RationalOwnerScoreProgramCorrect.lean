import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreProgram
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreDualIff
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreNormalization
import FairDivision.Computation.Optimization.Convexity.ShortLongRows

/-!
# Correctness of the executable owner-score feasibility test

The tagged finite rational inequalities are equivalent to the positive
owner-adjusted-score dual certificate. This closes the logical gap between
the optional compact exact search and constrained fractional efficiency.
No polynomial bit-time claim is made about the generic basis scanner.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private theorem ownerProgramPositiveEval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (i : Fin n) (z : (Fin n ⊕ Fin n) → ℚ) :
    (∑ c : Fin n ⊕ Fin n,
      ownerScoreProgramCoeff v A (.inl i) c * z c) = z (.inl i) := by
  simp [ownerScoreProgramCoeff, ownerPositiveCoeff,
    Fintype.sum_sum_type, ite_mul, Fintype.sum_ite_eq']

private theorem ownerProgramScoreEval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (i : Fin n) (g : Fin m) (z : (Fin n ⊕ Fin n) → ℚ) :
    (∑ c : Fin n ⊕ Fin n,
      ownerScoreProgramCoeff v A (.inr (.inl (i, g))) c * z c) =
      z (.inl (A g)) * v (A g) g - z (.inr (A g)) -
        (z (.inl i) * v i g - z (.inr i)) := by
  simp only [ownerScoreProgramCoeff, ownerScoreCoeff,
    Fintype.sum_sum_type, sub_mul, Finset.sum_sub_distrib]
  simp [ite_mul, Fintype.sum_ite_eq'] <;> ring

private theorem ownerProgramSignEval {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (i : Fin n) (z : (Fin n ⊕ Fin n) → ℚ) :
    (∑ c : Fin n ⊕ Fin n,
      ownerScoreProgramCoeff v A (.inr (.inr i)) c * z c) =
      if ownerScoreShortRow A i then -z (.inr i) else z (.inr i) := by
  by_cases h : ownerScoreShortRow A i = true
  · simp [ownerScoreProgramCoeff, h, Fintype.sum_sum_type,
      ite_mul, Fintype.sum_ite_eq']
  · have hf : ownerScoreShortRow A i = false := Bool.eq_false_iff.mpr h
    simp [ownerScoreProgramCoeff, hf, Fintype.sum_sum_type,
      ite_mul, Fintype.sum_ite_eq']

private theorem ownerProgramShortOfZero {n m : ℕ}
    (A : Allocation n m) (i : Fin n) (h : rowExtra A i = 0) :
    ownerScoreShortRow A i = true := by
  simp [ownerScoreShortRow, card_eq_floor_of_rowExtra_zero A i h]

private theorem ownerProgramLongOfOne {n m : ℕ}
    (A : Allocation n m) (i : Fin n) (h : rowExtra A i = 1) :
    ownerScoreShortRow A i = false := by
  have hc := card_eq_succ_floor_of_rowExtra_one A i h
  simp [ownerScoreShortRow, hc]

/-- The tagged weak system is exactly the normalized owner-score certificate
for a balanced allocation. -/
theorem ownerScoreProgramFeasible_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (hA : IsBalanced A) (z : (Fin n ⊕ Fin n) → ℚ) :
    (∀ row : OwnerScoreProgramRow n m,
      ownerScoreProgramRhs row ≤
        ∑ c : Fin n ⊕ Fin n, ownerScoreProgramCoeff v A row c * z c) ↔
      (∀ i : Fin n, 1 ≤ z (.inl i)) ∧
      (∀ i g,
        z (.inl i) * v i g - z (.inr i) ≤
          z (.inl (A g)) * v (A g) g - z (.inr (A g))) ∧
      (∀ i : Fin n, rowExtra A i = 0 → z (.inr i) ≤ 0) ∧
      (∀ i : Fin n, rowExtra A i = 1 → 0 ≤ z (.inr i)) := by
  constructor
  · intro hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi := hz (.inl i)
      rw [ownerProgramPositiveEval] at hi
      simpa [ownerScoreProgramRhs] using hi
    · intro i g
      have hig := hz (.inr (.inl (i, g)))
      rw [ownerProgramScoreEval] at hig
      dsimp [ownerScoreProgramRhs] at hig
      linarith
    · intro i hi
      have hzsign := hz (.inr (.inr i))
      rw [ownerProgramSignEval, ownerProgramShortOfZero A i hi] at hzsign
      dsimp [ownerScoreProgramRhs] at hzsign
      linarith
    · intro i hi
      have hzsign := hz (.inr (.inr i))
      rw [ownerProgramSignEval, ownerProgramLongOfOne A i hi] at hzsign
      dsimp [ownerScoreProgramRhs] at hzsign
      exact hzsign
  · rintro ⟨hpositive, hscore, hshort, hlong⟩ row
    rcases row with i | ⟨i, g⟩ | i
    · rw [ownerProgramPositiveEval]
      exact hpositive i
    · rw [ownerProgramScoreEval]
      dsimp [ownerScoreProgramRhs]
      linarith [hscore i g]
    · rw [ownerProgramSignEval]
      dsimp [ownerScoreProgramRhs]
      rcases rowExtra_zero_or_one A hA i with hi | hi
      · rw [ownerProgramShortOfZero A i hi]
        exact neg_nonneg.mpr (hshort i hi)
      · rw [ownerProgramLongOfOne A i hi]
        exact hlong i hi

/-- A returned executable witness certifies constrained fractional Pareto
optimality of a balanced integral allocation. -/
theorem ownerScoreProgramSearch_sound {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (hA : IsBalanced A)
    (z : (Fin n ⊕ Fin n) → ℚ)
    (hz : ownerScoreProgramSearch v A = some z) :
    IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  have hfeas := weakIndexedWitnessSearch_sound
    (ownerScoreProgramRowEquiv n m)
    (ownerScoreProgramColumnEquiv n)
    (ownerScoreProgramCoeff v A)
    (ownerScoreProgramRhs (n := n) (m := m)) z hz
  obtain ⟨hpositive, hscore, hshort, hlong⟩ :=
    (ownerScoreProgramFeasible_iff v A hA z).mp hfeas
  apply (rational_owner_score_dual_iff_fPO hn v A hA).mp
  refine ⟨(fun i => z (.inl i)), (fun i => z (.inr i)), ?_,
    hscore, hshort, hlong⟩
  intro i
  linarith [hpositive i]

/-- Every constrained-fPO balanced integral allocation has a witness found
by the executable search. -/
theorem ownerScoreProgramSearch_complete {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hfpo : IsConstrainedFPO (fun i g => (v i g : ℝ)) A) :
    ownerScoreProgramSearch v A ≠ none := by
  obtain ⟨α, ξ, hpositive, hscore, hshort, hlong⟩ :=
    exists_normalized_rational_owner_score_dual_of_fPO hn v A hA hfpo
  let z : (Fin n ⊕ Fin n) → ℚ
    | .inl i => α i
    | .inr i => ξ i
  have hfeas : ∀ row : OwnerScoreProgramRow n m,
      ownerScoreProgramRhs row ≤
        ∑ c : Fin n ⊕ Fin n, ownerScoreProgramCoeff v A row c * z c :=
    (ownerScoreProgramFeasible_iff v A hA z).mpr (by
      simpa [z] using
        (show (∀ i : Fin n, 1 ≤ α i) ∧
          (∀ i g, α i * v i g - ξ i ≤
            α (A g) * v (A g) g - ξ (A g)) ∧
          (∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0) ∧
          (∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i)
          from ⟨hpositive, hscore, hshort, hlong⟩))
  exact weakIndexedWitnessSearch_complete
    (ownerScoreProgramRowEquiv n m)
    (ownerScoreProgramColumnEquiv n)
    (ownerScoreProgramCoeff v A)
    (ownerScoreProgramRhs (n := n) (m := m)) z hfeas

/-- Exact logical correctness of the optional owner-score decision procedure.
The exact search has no certified polynomial bit-time bound yet. -/
theorem ownerScoreProgramSearch_correct {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (hA : IsBalanced A) :
    (ownerScoreProgramSearch v A).isSome = true ↔
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  constructor
  · intro hsome
    cases hs : ownerScoreProgramSearch v A with
    | none => simp [hs] at hsome
    | some z => exact ownerScoreProgramSearch_sound hn v A hA z hs
  · intro hfpo
    have hnot := ownerScoreProgramSearch_complete hn v A hA hfpo
    cases hs : ownerScoreProgramSearch v A with
    | none => exact (hnot hs).elim
    | some z => simp [hs]

end FairDivision.FE
