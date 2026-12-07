import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoLowerMixed
import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandSlack

/-!
# Explicit optimal HZ dual for a low/middle mixed buyer

When a buyer values one good group at one half, another at one, and all
other goods at zero, prices `q<1<m` admit a unit-size, unit-budget bundle
mixing the two groups. Its attained value equals the proposed dual value.
This proves optimality of the exact mixed dual used in the manuscript's
cheap-low branch, under the separate positive-gap inequality `q<m/2`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The mixed bundle itself, with the low fraction `(m−1)/(m−q)`. -/
noncomputable def hzLowerMixedBundle {A : ℕ}
    (gL gM : Fin A) (q m : ℝ) : Fin A → ℝ :=
  fun g =>
    (if g = gL then (m - 1) / (m - q) else 0) +
      (if g = gM then (1 - q) / (m - q) else 0)

/-- The exact two-good mixed bundle witnesses optimality of the dual.
The price separation lower bound ensures `β≤1`, as required by the
finite HZ dual predicate. -/
theorem hzLowerMixedDual_optimal {A : ℕ}
    (u : Fin A → ℝ) (p : Fin A → ℝ)
    (L M : Finset (Fin A))
    (gL gM : Fin A) (hgL : gL ∈ L) (hgM : gM ∈ M)
    (hdisj : Disjoint L M)
    (q m : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hm1 : 1 < m) (hcheap : q < m / 2)
    (hDhalf : 1 / 2 ≤ m - q)
    (hp : ∀ g, 0 ≤ p g)
    (hpriceL : ∀ g ∈ L, p g = q)
    (hpriceM : ∀ g ∈ M, p g = m)
    (hu : ∀ g, u g =
      if g ∈ L then 1 / 2 else if g ∈ M then 1 else 0) :
    IsHZDemandDualOptimal u p
      (1 / (2 * (m - q)))
      ((m - 2 * q) / (2 * (m - q))) := by
  classical
  let D : ℝ := m - q
  let β : ℝ := 1 / (2 * D)
  let μ : ℝ := (m - 2 * q) / (2 * D)
  let y := hzLowerMixedBundle gL gM q m
  have hD : 0 < D := by dsimp [D]; linarith
  have hDne : m - q ≠ 0 := ne_of_gt hD
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
    linarith [hDhalf]
  have hμ0 : 0 ≤ μ := by
    dsimp [μ]
    have hnum : 0 ≤ m - 2 * q := by linarith
    positivity
  have hLowWeight0 : 0 ≤ (m - 1) / (m - q) :=
    div_nonneg (by linarith) (le_of_lt hD)
  have hHighWeight0 : 0 ≤ (1 - q) / (m - q) :=
    div_nonneg (by linarith) (le_of_lt hD)
  have hgm : gL ≠ gM := by
    intro heq
    subst gM
    exact (Finset.disjoint_left.mp hdisj) hgL hgM
  have hweight (f : Fin A → ℝ) :
      (∑ g : Fin A, y g * f g) =
        ((m - 1) / D) * f gL + ((1 - q) / D) * f gM := by
    simp [y, hzLowerMixedBundle, D, Finset.sum_add_distrib,
      add_mul, hgm]
  have hmass : (m - 1) / D + (1 - q) / D = 1 := by
    dsimp only [D]
    field_simp [hDne] <;> ring
  have hspend : q * ((m - 1) / D) +
      m * ((1 - q) / D) = 1 := by
    dsimp only [D]
    field_simp [hDne] <;> ring
  have hvalue : ((m - 1) / D) * (1 / 2) +
      ((1 - q) / D) = β + μ := by
    dsimp only [β, μ, D]
    field_simp [hDne] <;> ring
  have hoption : β * q + μ = 1 / 2 ∧ β * m + μ = 1 :=
    hzLowerMixedDual_option_equalities q m hD
  have hgoods : ∀ g, u g ≤ β * p g + μ := by
    intro g
    by_cases hgL' : g ∈ L
    · rw [hu g, if_pos hgL', hpriceL g hgL']
      exact le_of_eq hoption.1.symm
    · by_cases hgM' : g ∈ M
      · rw [hu g, if_neg hgL', if_pos hgM', hpriceM g hgM']
        exact le_of_eq hoption.2.symm
      · rw [hu g, if_neg hgL', if_neg hgM']
        nlinarith [mul_nonneg hβ0 (hp g)]
  have hy : IsHZBudgetBundle p y := by
    refine ⟨?_, ?_, ?_⟩
    · intro g
      dsimp [y, hzLowerMixedBundle]
      apply add_nonneg
      · by_cases h : g = gL <;> simp [h, hLowWeight0]
      · by_cases h : g = gM <;> simp [h, hHighWeight0]
    · have h := hweight (fun _ => (1 : ℝ))
      simpa [hmass] using h
    · have h := hweight p
      rw [hpriceL gL hgL, hpriceM gM hgM] at h
      have hpSum : (∑ g : Fin A, p g * y g) = 1 := by
        calc
          (∑ g : Fin A, p g * y g) =
              ∑ g : Fin A, y g * p g := by
                apply Finset.sum_congr rfl
                intro g _
                ring
          _ = q * ((m - 1) / D) + m * ((1 - q) / D) := by
            rw [h]
            ring
          _ = 1 := hspend
      exact le_of_eq hpSum
  have hvalueY : (∑ g : Fin A, y g * u g) = β + μ := by
    rw [hweight u]
    have hgMnotL : gM ∉ L :=
      fun h => (Finset.disjoint_left.mp hdisj) h hgM
    rw [hu gL, if_pos hgL, hu gM,
      if_neg hgMnotL, if_pos hgM]
    simpa using hvalue
  exact ⟨hβ0, hβ1, hμ0, hgoods, y, hy, hvalueY⟩

end FairDivision.FE.Hardness
