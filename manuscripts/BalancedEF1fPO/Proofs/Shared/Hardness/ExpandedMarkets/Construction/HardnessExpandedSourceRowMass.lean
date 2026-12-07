import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection

/-!
# Row supply in the source projection

Every original copied agent contributes at most one unit of original-good
mass. Every interpolation agent does likewise. The projected source row
therefore exceeds one by at most its interpolation population divided by
`k`. This is the manuscript's row-surplus estimate before forbidden-edge
deletion and column completion.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- In any row of the expanded matching, mass on original-good copies
is at most the row's unit supply. -/
theorem expandedOriginalGood_row_le_one {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (a : Fin (expandedAgentCount n k T)) :
    (∑ g : Fin n, ∑ c : Fin k,
      x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) ≤ 1 := by
  exact CopyProjection.originalGood_row_le_one (expandedGoodCode n k T d)
    (x a) (hx.1 a) (hx.2.1 a)

/-- The raw source row has its unit original-copy capacity plus at most
`2T-1` interpolation rows, averaged over `k` copies. -/
theorem expandedProjectedSourceMass_row_le {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x) (hk : 0 < k)
    (i : Fin n) :
    (∑ g : Fin n, expandedProjectedSourceMass (d := d) x i g) ≤
      1 + (((2 * T - 1 : ℕ) : ℝ) / (k : ℝ)) := by
  exact CopyProjection.projected_row_le
    (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) hk
    (fun i a => expandedOriginalGood_row_le_one (d := d) x hx _)
    (fun i t => expandedOriginalGood_row_le_one (d := d) x hx _) i


/-- The total positive row surplus after retaining only allowed source
assignments is at most the interpolation population divided by `k`.
Deleting forbidden pairs can only lower a row sum. -/
theorem expandedRetainedSourceMass_total_rowSurplus_le {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x) (hk : 0 < k) :
    (∑ i : Fin n,
      max ((∑ g : Fin n,
        expandedRetainedSourceMass (d := d) u q x i g) - 1) 0) ≤
      (interpolationCount n T : ℝ) / (k : ℝ) := by
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdelta : 0 ≤ (((2 * T - 1 : ℕ) : ℝ) / (k : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hkreal)
  have hrow (i : Fin n) :
      (∑ g : Fin n,
        expandedRetainedSourceMass (d := d) u q x i g) ≤
      1 + (((2 * T - 1 : ℕ) : ℝ) / (k : ℝ)) := by
    calc
      _ ≤ ∑ g : Fin n, expandedProjectedSourceMass (d := d) x i g := by
        apply Finset.sum_le_sum
        intro g _
        exact expandedRetainedSourceMass_le_projected
          (d := d) u q x hx.1 i g
      _ ≤ _ := expandedProjectedSourceMass_row_le (d := d) x hx hk i
  calc
    _ ≤ ∑ _i : Fin n,
        (((2 * T - 1 : ℕ) : ℝ) / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      apply max_le
      · linarith [hrow i]
      · exact hdelta
    _ = (interpolationCount n T : ℝ) / (k : ℝ) := by
      simp [interpolationCount, Nat.cast_mul] <;> ring

end FairDivision.FE.Hardness
