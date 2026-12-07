import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUniversalMass
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Independent price floor from a cheap utility-one group

If a high good costs at most one, every buyer who values that good at one
can buy it outright. Near-optimality then forces almost a whole unit of
high goods per such buyer. A small high supply contradicts this demand.
This argument does not use a zero mass-dual multiplier or the later
Claim 1 high-price crowding comparison.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A utility-one good priced at most one is a feasible unit bundle. -/
theorem hzCheapUnitGood_benchmark {A : ℕ}
    (u : Fin A → ℝ) (p : Fin A → ℝ)
    (g₀ : Fin A) (hp₀ : p g₀ ≤ 1) (hu₀ : u g₀ = 1) :
    ∃ y : Fin A → ℝ, IsHZBudgetBundle p y ∧
      (∑ g : Fin A, y g * u g) = 1 := by
  classical
  let y : Fin A → ℝ := fun g => if g = g₀ then 1 else 0
  refine ⟨y, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro g
      dsimp [y]
      split_ifs <;> norm_num
    · simp [y]
    · simpa [y] using hp₀
  · simpa [y] using hu₀

/-- A population larger than the high supply cannot face any high-good
price at most one when each outside option is worth at most one half. -/
theorem hzHighPrice_gt_one_of_cheapBenchmark {A : ℕ}
    (ε : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I H : Finset (Fin A))
    (hhigh : ∀ i ∈ I, ∀ g ∈ H, u i g = 1)
    (hother : ∀ i ∈ I, ∀ g ∉ H, u i g ≤ 1 / 2)
    (hcapacity : (H.card : ℝ) < (I.card : ℝ) * (1 - 2 * ε)) :
    ∀ g ∈ H, 1 < p g := by
  classical
  intro g₀ hg₀
  by_contra hnot
  have hp₀ : p g₀ ≤ 1 := le_of_not_gt hnot
  have hx := hHZ.1
  have hmass (i : Fin A) (hi : i ∈ I) :
      1 - 2 * ε ≤ bundleMass x H i := by
    obtain ⟨y, hy, hvalue⟩ :=
      hzCheapUnitGood_benchmark (u i) p g₀ hp₀ (hhigh i hi g₀ hg₀)
    have hbest := hHZ.2.2.2.2.1 i y hy
    rw [hvalue] at hbest
    have hterm (g : Fin A) :
        x i g * u i g ≤
          (1 / 2) * x i g +
            (if g ∈ H then (1 / 2) * x i g else 0) := by
      by_cases hg : g ∈ H
      · simp only [if_pos hg, hhigh i hi g hg, mul_one]
        nlinarith
      · have hu := mul_le_mul_of_nonneg_left (hother i hi g hg)
          (hx.1 i g)
        simpa [hg, mul_comm] using hu
    have hutility : crossValue u x i i ≤
        1 / 2 + (1 / 2) * bundleMass x H i := by
      unfold crossValue
      calc
        (∑ g : Fin A, x i g * u i g) ≤
            ∑ g : Fin A,
              ((1 / 2) * x i g +
                (if g ∈ H then (1 / 2) * x i g else 0)) := by
                  apply Finset.sum_le_sum
                  intro g _
                  exact hterm g
        _ = 1 / 2 + (1 / 2) * bundleMass x H i := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hx.2.1 i]
          simp [bundleMass, Finset.sum_ite, Finset.mul_sum]
    linarith
  have htotal : (I.card : ℝ) * (1 - 2 * ε) ≤
      ∑ i ∈ I, bundleMass x H i := by
    calc
      (I.card : ℝ) * (1 - 2 * ε) =
          ∑ _i ∈ I, (1 - 2 * ε) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, bundleMass x H i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hmass i hi
  have hsupply := groupBundleMass_le_supply x hx I H
  linarith

end FairDivision.FE.Hardness
