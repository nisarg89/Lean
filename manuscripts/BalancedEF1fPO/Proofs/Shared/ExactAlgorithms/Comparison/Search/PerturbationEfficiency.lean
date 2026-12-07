import FairDivision.Computation.Optimization.Convexity.Welfare
import FairDivision.Finite.Fractional

/-!
# Quantitative efficiency under a value perturbation

This is the analytic half of the manuscript's Pareto-improvement gap lemma.
The companion arithmetic half supplies a lower bound on a genuine Pareto
improvement for integer valuations.  Keeping the two halves separate lets the
same estimate serve the PPAD-membership and fixed-agent algorithms.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A normalized positive welfare vector has every coordinate at most one. -/
theorem normalizedWeight_le_one {n : ℕ} (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin n, α i = 1)
    (i : Fin n) : α i ≤ 1 := by
  have hi : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (fun j _ => hα j) (Finset.mem_univ i)
  simpa [hsum] using hi

/-- Changing each value by at most `η` changes normalized weighted welfare
of any complete fractional allocation by at most `m η` in this direction. -/
theorem weightedWelfare_perturb_le {n m : ℕ}
    (v v' : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (x : Fin n → Fin m → ℝ) (η : ℝ)
    (hη : 0 ≤ η)
    (hvalues : ∀ i g, v' i g ≤ v i g + η)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1)
    (hx : ∀ i g, 0 ≤ x i g)
    (hcolumns : ∀ g, ∑ i : Fin n, x i g = 1) :
    weightedWelfare v' α x ≤ weightedWelfare v α x + (m : ℝ) * η := by
  have hrow (i : Fin n) :
      α i * fractionalValue v' x i ≤
        α i * fractionalValue v x i +
          ∑ g : Fin m, α i * x i g * η := by
    unfold fractionalValue
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g _
    have hnonneg : 0 ≤ α i * x i g := mul_nonneg (hα0 i) (hx i g)
    have h := mul_le_mul_of_nonneg_left (hvalues i g) hnonneg
    nlinarith
  have hsumrow := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  have hcolumn (g : Fin m) :
      ∑ i : Fin n, α i * x i g ≤ 1 := by
    calc
      ∑ i : Fin n, α i * x i g ≤ ∑ i : Fin n, x i g := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [mul_le_mul_of_nonneg_right (hα1 i) (hx i g)]
      _ = 1 := hcolumns g
  have herr :
      (∑ i : Fin n, ∑ g : Fin m, α i * x i g * η) ≤
        (m : ℝ) * η := by
    rw [Finset.sum_comm]
    calc
      (∑ g : Fin m, ∑ i : Fin n, α i * x i g * η)
          = ∑ g : Fin m, (∑ i : Fin n, α i * x i g) * η := by
            congr 1
            ext g
            rw [Finset.sum_mul]
      _ ≤ ∑ _g : Fin m, (1 : ℝ) * η := by
            apply Finset.sum_le_sum
            intro g _
            exact mul_le_mul_of_nonneg_right (hcolumn g) hη
      _ = (m : ℝ) * η := by simp
  unfold weightedWelfare
  rw [Finset.sum_add_distrib] at hsumrow
  linarith

/-- The symmetric uniform bound on perturbed welfare. -/
theorem weightedWelfare_perturb_abs_le {n m : ℕ}
    (v v' : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (x : Fin n → Fin m → ℝ) (η : ℝ)
    (hη : 0 ≤ η)
    (hvalues : ∀ i g, |v' i g - v i g| ≤ η)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1)
    (hx : ∀ i g, 0 ≤ x i g)
    (hcolumns : ∀ g, ∑ i : Fin n, x i g = 1) :
    |weightedWelfare v' α x - weightedWelfare v α x| ≤
      (m : ℝ) * η := by
  apply abs_le.mpr
  constructor
  · have h := weightedWelfare_perturb_le v' v α x η hη
      (fun i g => by have := abs_le.mp (hvalues i g); linarith)
      hα0 hα1 hx hcolumns
    linarith
  · have h := weightedWelfare_perturb_le v v' α x η hη
      (fun i g => by have := abs_le.mp (hvalues i g); linarith)
      hα0 hα1 hx hcolumns
    linarith

end FairDivision.FE

namespace FairDivision.FE

open FairDivision.Optimization

/-- A Pareto improvement with total gain `g` has weighted welfare gain at
least `ρ g` when every welfare weight is at least `ρ`. -/
theorem weighted_gain_of_pareto_gain {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A : Allocation n m) (x : Fin n → Fin m → ℝ)
    (ρ g : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ i, ρ ≤ α i)
    (hdom : ∀ i, additiveValue v i (bundle A i) ≤ fractionalValue v x i)
    (hgain : g ≤ ∑ i : Fin n,
      (fractionalValue v x i - additiveValue v i (bundle A i))) :
    ρ * g ≤ weightedWelfare v α x -
      weightedWelfare v α (integralFractional A) := by
  have hsum :
      ρ * (∑ i : Fin n,
        (fractionalValue v x i - additiveValue v i (bundle A i))) ≤
      ∑ i : Fin n,
        α i * (fractionalValue v x i - additiveValue v i (bundle A i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hρ i) (sub_nonneg.mpr (hdom i))
  have hreal :
      (∑ i : Fin n,
        α i * (fractionalValue v x i - additiveValue v i (bundle A i))) =
      weightedWelfare v α x -
        weightedWelfare v α (integralFractional A) := by
    simp [weightedWelfare, fractionalValue_integral,
      mul_sub, Finset.sum_sub_distrib]
  rw [hreal] at hsum
  have hmul := mul_le_mul_of_nonneg_left hgain hρ0
  linarith

/-- The second half of the manuscript's quantitative Pareto-gap lemma.
The first half supplies `hgap` from integrality and a determinant bound. -/
theorem fpo_of_perturbed_welfare_max_of_gap {n m : ℕ}
    (v v' : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A : Allocation n m) (ρ g η : ℝ)
    (hη : 0 ≤ η) (hρ : 0 < ρ)
    (hvalues : ∀ i j, |v' i j - v i j| ≤ η)
    (hα : ∀ i, ρ ≤ α i) (hαsum : ∑ i : Fin n, α i = 1)
    (hsmall : 2 * (m : ℝ) * η < ρ * g)
    (hgap : ¬ IsConstrainedFPO v A →
      ∃ x : Fin n → Fin m → ℝ,
        IsBalancedFractional x ∧
        (∀ i, additiveValue v i (bundle A i) ≤ fractionalValue v x i) ∧
        g ≤ ∑ i : Fin n,
          (fractionalValue v x i - additiveValue v i (bundle A i)))
    (hmax : ∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
      weightedWelfare v' α x ≤
        weightedWelfare v' α (integralFractional A)) :
    IsConstrainedFPO v A := by
  by_contra hnot
  obtain ⟨x, hx, hdom, hgain⟩ := hgap hnot
  have hα0 (i : Fin n) : 0 ≤ α i := le_trans (le_of_lt hρ) (hα i)
  have hα1 (i : Fin n) : α i ≤ 1 := normalizedWeight_le_one α hα0 hαsum i
  have hxa := weightedWelfare_perturb_abs_le v v' α x η hη hvalues
    hα0 hα1 hx.1 hx.2.1
  have hAa := weightedWelfare_perturb_abs_le v v' α
    (integralFractional A) η hη hvalues hα0 hα1
    (integralFractional_nonneg A) (integralFractional_column A)
  have hg := weighted_gain_of_pareto_gain v α A x ρ g (le_of_lt hρ) hα hdom hgain
  have hm := hmax x hx
  have hxa' := abs_le.mp hxa
  have hAa' := abs_le.mp hAa
  linarith

end FairDivision.FE
