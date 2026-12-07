import FairDivision.Finite.ExactFairness.SupportedTransportationReachability

/-!
# A supported transfer along one positive matrix entry

After columns are reindexed by an allowed perfect matching, a positive
off-diagonal entry `K i j` can be moved to the allowed diagonal entry
`K j j`. This is the elementary move in the row-balancing path.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- Move `δ` units in column `j` from row `i` to its matched row `j`. -/
def moveToDiagonal {n : ℕ} (K : Fin n → Fin n → ℝ)
    (i j : Fin n) (δ : ℝ) (a b : Fin n) : ℝ :=
  K a b + (if a = j ∧ b = j then δ else 0) -
    (if a = i ∧ b = j then δ else 0)

/-- A one-arc move leaves every column sum unchanged. -/
theorem moveToDiagonal_columnSum {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j : Fin n) (δ : ℝ) (b : Fin n) :
    (∑ a : Fin n, moveToDiagonal K i j δ a b) = ∑ a : Fin n, K a b := by
  classical
  by_cases hb : b = j
  · subst b
    simp [moveToDiagonal, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · simp [moveToDiagonal, hb]

/-- The source row loses exactly `δ` units. -/
theorem moveToDiagonal_sourceRow {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j : Fin n) (δ : ℝ) (hij : i ≠ j) :
    rowMass (moveToDiagonal K i j δ) i = rowMass K i - δ := by
  classical
  simp [rowMass, moveToDiagonal, hij, Finset.sum_sub_distrib]

/-- The destination row gains exactly `δ` units. -/
theorem moveToDiagonal_targetRow {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j : Fin n) (δ : ℝ) (hij : i ≠ j) :
    rowMass (moveToDiagonal K i j δ) j = rowMass K j + δ := by
  classical
  have hji : j ≠ i := Ne.symm hij
  simp [rowMass, moveToDiagonal, hji, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

/-- Every other row keeps its mass. -/
theorem moveToDiagonal_otherRow {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j a : Fin n) (δ : ℝ)
    (hai : a ≠ i) (haj : a ≠ j) :
    rowMass (moveToDiagonal K i j δ) a = rowMass K a := by
  simp [rowMass, moveToDiagonal, hai, haj]

/-- Nonnegative entries stay nonnegative when the transferred amount
is at most the source entry. -/
theorem moveToDiagonal_nonneg {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j : Fin n) (δ : ℝ)
    (hij : i ≠ j) (hK : ∀ a b, 0 ≤ K a b)
    (hδ : 0 ≤ δ) (hcap : δ ≤ K i j) :
    ∀ a b, 0 ≤ moveToDiagonal K i j δ a b := by
  intro a b
  by_cases hsource : a = i ∧ b = j
  · rcases hsource with ⟨rfl, rfl⟩
    simp [moveToDiagonal, hij]
    linarith
  · by_cases htarget : a = j ∧ b = j
    · obtain ⟨ha, hb⟩ := htarget
      subst a
      subst b
      have hji : j ≠ i := Ne.symm hij
      simp [moveToDiagonal, hji]
      linarith [hK j j]
    · simp [moveToDiagonal, hsource, htarget]
      exact hK a b

/-- A one-arc move preserves stochastic columns. -/
theorem moveToDiagonal_columnStochastic {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j : Fin n) (δ : ℝ)
    (hij : i ≠ j) (hK : IsColumnStochastic K)
    (hδ : 0 ≤ δ) (hcap : δ ≤ K i j) :
    IsColumnStochastic (moveToDiagonal K i j δ) := by
  refine ⟨moveToDiagonal_nonneg K i j δ hij hK.1 hδ hcap, ?_⟩
  intro b
  rw [moveToDiagonal_columnSum]
  exact hK.2 b

/-- Only the source entry and the matched diagonal can change, so
support stays inside an allowed relation. -/
theorem moveToDiagonal_supported {n : ℕ}
    (E : Fin n → Fin n → Prop) (K : Fin n → Fin n → ℝ)
    (i j : Fin n) (δ : ℝ) (hK : SupportedOn E K)
    (hdiag : E j j) (hδ : 0 ≤ δ) (hcap : δ ≤ K i j) :
    SupportedOn E (moveToDiagonal K i j δ) := by
  intro a b hab
  by_cases htarget : a = j ∧ b = j
  · obtain ⟨ha, hb⟩ := htarget
    subst a
    subst b
    exact hdiag
  · by_cases hsource : a = i ∧ b = j
    · obtain ⟨ha, hb⟩ := hsource
      subst a
      subst b
      by_cases hval : K i j = 0
      · have hδzero : δ = 0 := le_antisymm (by simpa [hval] using hcap) hδ
        simp [moveToDiagonal, htarget, hval, hδzero] at hab
      · exact hK i j hval
    · have hold : K a b ≠ 0 := by
        simpa [moveToDiagonal, htarget, hsource] using hab
      exact hK a b hold


/-- One transfer changes at most two entries by `δ` in entrywise `L¹`.
The bound also holds when the source and target coincide. -/
theorem moveToDiagonal_l1_le {n : ℕ}
    (K : Fin n → Fin n → ℝ) (i j : Fin n) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ a : Fin n, ∑ b : Fin n,
      |moveToDiagonal K i j δ a b - K a b|) ≤ 2 * δ := by
  classical
  calc
    (∑ a : Fin n, ∑ b : Fin n,
        |moveToDiagonal K i j δ a b - K a b|) ≤
        ∑ a : Fin n, ∑ b : Fin n,
          (|(if a = j ∧ b = j then δ else 0)| +
            |(if a = i ∧ b = j then δ else 0)|) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have hdiff : moveToDiagonal K i j δ a b - K a b =
          (if a = j ∧ b = j then δ else 0) -
            (if a = i ∧ b = j then δ else 0) := by
        unfold moveToDiagonal
        ring
      rw [hdiff]
      simpa [sub_eq_add_neg] using (abs_add_le
        (if a = j ∧ b = j then δ else 0)
        (-(if a = i ∧ b = j then δ else 0)))
    _ = 2 * δ := by
      have hinner : (∑ b : Fin n,
          |(if b = j then δ else 0)|) = δ := by
        calc
          _ = ∑ b : Fin n, (if b = j then δ else 0) := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases hb : b = j <;> simp [hb, abs_of_nonneg hδ]
          _ = δ := by simp
      have hsingle (x : Fin n) :
          (∑ a : Fin n, ∑ b : Fin n,
            |(if a = x ∧ b = j then δ else 0)|) = δ := by
        calc
          _ = ∑ a : Fin n, (if a = x then δ else 0) := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : a = x
            · simpa [ha] using hinner
            · simp [ha]
          _ = δ := by simp
      calc
        _ = (∑ a : Fin n, ∑ b : Fin n,
              |(if a = j ∧ b = j then δ else 0)|) +
            (∑ a : Fin n, ∑ b : Fin n,
              |(if a = i ∧ b = j then δ else 0)|) := by
                simp only [Finset.sum_add_distrib]
        _ = 2 * δ := by rw [hsingle j, hsingle i]; ring

end FairDivision.Finite
