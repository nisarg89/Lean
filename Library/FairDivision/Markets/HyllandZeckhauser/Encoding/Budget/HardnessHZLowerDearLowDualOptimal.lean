import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandSlack

/-!
# Explicit optimal HZ dual when the low option is dear

For a lower-link buyer with low value one half and middle value one,
`q≥m/2` makes a middle good the best value per unit of budget. Buying
`1/m` of a middle good and filling the unit-size row with a zero-price,
zero-value good attains the dual `(β,μ)=(1/m,0)`. This gives the explicit
budget-multiplier lower bound needed in the first low/middle direction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

noncomputable def hzLowerDearLowBundle {A : ℕ}
    (gM g₀ : Fin A) (m : ℝ) : Fin A → ℝ :=
  fun g =>
    (if g = gM then 1 / m else 0) +
      (if g = g₀ then 1 - 1 / m else 0)

theorem hzLowerDearLowDual_optimal {A : ℕ}
    (u : Fin A → ℝ) (p : Fin A → ℝ)
    (L M : Finset (Fin A))
    (gM g₀ : Fin A) (hgM : gM ∈ M)
    (q m : ℝ) (hm1 : 1 ≤ m) (hdear : m / 2 ≤ q)
    (hp : ∀ g, 0 ≤ p g)
    (hpriceL : ∀ g ∈ L, p g = q)
    (hpriceM : ∀ g ∈ M, p g = m)
    (hp₀ : p g₀ = 0) (hu₀ : u g₀ = 0)
    (hu : ∀ g, u g =
      if g ∈ L then 1 / 2 else if g ∈ M then 1 else 0)
    (hdisj : Disjoint L M) :
    IsHZDemandDualOptimal u p (1 / m) 0 := by
  classical
  let β : ℝ := 1 / m
  let y := hzLowerDearLowBundle gM g₀ m
  have hm0 : 0 < m := by linarith
  have hmne : m ≠ 0 := ne_of_gt hm0
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    apply (div_le_iff₀ hm0).2
    linarith
  have hfill0 : 0 ≤ 1 - 1 / m := by
    change (1 / m) ≤ 1 at hβ1
    linarith
  have hgMnotL : gM ∉ L :=
    fun h => (Finset.disjoint_left.mp hdisj) h hgM
  have huM : u gM = 1 := by
    rw [hu gM, if_neg hgMnotL, if_pos hgM]
  have hdiff : gM ≠ g₀ := by
    intro h
    subst g₀
    linarith
  have hweight (f : Fin A → ℝ) :
      (∑ g : Fin A, y g * f g) =
        (1 / m) * f gM + (1 - 1 / m) * f g₀ := by
    simp [y, hzLowerDearLowBundle, Finset.sum_add_distrib,
      add_mul, hdiff]
  have hgoods : ∀ g, u g ≤ β * p g := by
    intro g
    by_cases hgL : g ∈ L
    · rw [hu g, if_pos hgL, hpriceL g hgL]
      have hdiv : (1 / 2 : ℝ) ≤ q / m :=
        (le_div_iff₀ hm0).2 (by linarith [hdear])
      simpa [β, div_eq_mul_inv, mul_comm] using hdiv
    · by_cases hgM' : g ∈ M
      · rw [hu g, if_neg hgL, if_pos hgM', hpriceM g hgM']
        simp [β, hmne]
      · rw [hu g, if_neg hgL, if_neg hgM']
        exact mul_nonneg hβ0 (hp g)
  have hy : IsHZBudgetBundle p y := by
    refine ⟨?_, ?_, ?_⟩
    · intro g
      dsimp [y, hzLowerDearLowBundle]
      apply add_nonneg
      · by_cases h : g=gM
        · rw [if_pos h]
          exact div_nonneg (by norm_num) hm0.le
        · rw [if_neg h]
      · by_cases h : g=g₀
        · rw [if_pos h]
          exact hfill0
        · rw [if_neg h]
    · have h := hweight (fun _ => (1 : ℝ))
      simpa using h
    · have h := hweight p
      rw [hpriceM gM hgM, hp₀] at h
      have hspend : (∑ g : Fin A, p g * y g) = 1 := by
        calc
          (∑ g : Fin A, p g * y g) =
              ∑ g : Fin A, y g * p g := by
                apply Finset.sum_congr rfl
                intro g _
                ring
          _ = (1 / m) * m + (1 - 1 / m) * 0 := h
          _ = 1 := by simp [hmne]
      exact le_of_eq hspend
  have hvalue : (∑ g : Fin A, y g * u g) = β := by
    rw [hweight u, huM, hu₀]
    simp [β]
  exact ⟨hβ0, hβ1, le_refl (0 : ℝ),
    (by intro g; simpa only [β,one_div,add_zero] using hgoods g), y, hy,
    (by simpa only [β,one_div,add_zero] using hvalue)⟩

end FairDivision.FE.Hardness
