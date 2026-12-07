import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedSecondStage
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedColumns

/-!
# Fixed changing-good sets on the expanded interpolation path

For a source agent, the first stage changes exactly the copies of her
value-one goods; the second changes exactly the copies of her value-half
goods. Universal goods stay at one, and balancing goods stay at zero.
These are row-level identities, with the source three-value promise used
at the original-copy endpoint.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Source goods that the agent values at one. -/
noncomputable def sourceHighSet {n : ℕ} (u : Fin n → Fin n → ℝ) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun h => u i h = 1)

/-- Source goods that the agent values at one half. -/
noncomputable def sourceMiddleSet {n : ℕ} (u : Fin n → Fin n → ℝ) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun h => u i h = 1 / 2)

/-- The first stage is the universal indicator plus `t/T` times the
fixed high-good indicator. -/
theorem expandedPath_firstStage_row {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (ht : t ≤ T)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t) g =
        (if g ∈ expandedUniversalSet n k T d then (1 : ℝ) else 0) +
        ((t : ℕ) : ℝ) / (T : ℝ) *
          (if g ∈ expandedOriginalGoodSet n k T d
              (sourceHighSet u i) then (1 : ℝ) else 0) := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((⟨h, c⟩ | universal) | zero)
  · rw [expandedPath_firstStage_originalGood u hT i h a c t ht]
    by_cases hh : u i h = 1
    · simp [expandedUniversalSet, expandedOriginalGoodSet,
        sourceHighSet, sourceHighDigit, code, hh]
    · simp [expandedUniversalSet, expandedOriginalGoodSet,
        sourceHighSet, sourceHighDigit, code, hh]
  · rw [expandedPath_universalValue u i a t universal]
    simp [expandedUniversalSet, expandedOriginalGoodSet, sourceHighSet, code]
  · rw [expandedPath_zeroValue u i a t zero]
    simp [expandedUniversalSet, expandedOriginalGoodSet, sourceHighSet, code]

/-- The second stage is the universal/high indicator plus a varying
multiple of the fixed middle-good indicator. -/
theorem expandedPath_secondStage_row {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hT : 0 < T) (i : Fin n) (a : Fin k)
    (t : ℕ) (htlower : T ≤ t) (htupper : t ≤ 2 * T)
    (g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u
      (expandedPathAgentNat n k T i a t) g =
        (if g ∈ expandedUniversalSet n k T d then (1 : ℝ) else 0) +
        (if g ∈ expandedOriginalGoodSet n k T d
          (sourceHighSet u i) then (1 : ℝ) else 0) +
        ((t - T : ℕ) : ℝ) / ((2 * T : ℕ) : ℝ) *
          (if g ∈ expandedOriginalGoodSet n k T d
            (sourceMiddleSet u i) then (1 : ℝ) else 0) := by
  classical
  let code := expandedGoodCode n k T d
  have hg : code (code.symm g) = g := code.apply_symm_apply g
  rw [← hg]
  rcases code.symm g with ((⟨h, c⟩ | universal) | zero)
  · rw [expandedPath_secondStage_originalGood u hT i h a c
      (hsource i h) t htlower htupper]
    by_cases hh : u i h = 1
    · simp [expandedUniversalSet, expandedOriginalGoodSet,
        sourceHighSet, sourceMiddleSet,
        sourceHighDigit, sourceMiddleDigit, code, hh]
    · by_cases hm : u i h = 1 / 2 <;>
        simp [expandedUniversalSet, expandedOriginalGoodSet,
          sourceHighSet, sourceMiddleSet,
          sourceHighDigit, sourceMiddleDigit, code, hh, hm]
  · rw [expandedPath_universalValue u i a t universal]
    simp [expandedUniversalSet, expandedOriginalGoodSet,
      sourceHighSet, sourceMiddleSet, code]
  · rw [expandedPath_zeroValue u i a t zero]
    simp [expandedUniversalSet, expandedOriginalGoodSet,
      sourceHighSet, sourceMiddleSet, code]

end FairDivision.FE.Hardness
