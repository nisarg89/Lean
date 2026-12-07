import FairDivision.Markets.Matching.DivisibleSupportedFace

/-!
# Complementary slackness on divisible efficient faces

The supported-pair feasibility LP in FE Section 5 is complete once an
EF+PO allocation and its positive weighted-welfare dual are available.
This module proves the exact algebraic part: equality of the equal-mass
primal and dual objectives forces every used pair to be a maximizing
recipient. The positive-support converse and exact divisible LP dual
existence are separate upstream inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Exact-mass duality gap as a sum of nonnegative edge slacks. -/
theorem divisible_dual_gap_eq {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x) :
    divisibleDualObjective ξ p - weightedWelfare v α x =
      ∑ i : Fin n, ∑ g : Fin m,
        (ξ i + p g - α i * v i g) * x i g := by
  have hrev :
      (∑ i : Fin n, ∑ g : Fin m, (ξ i + p g) * x i g) =
        divisibleDualObjective ξ p := by
    calc
      _ = (∑ i : Fin n, ξ i * (∑ g : Fin m, x i g)) +
            ∑ g : Fin m, p g * (∑ i : Fin n, x i g) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        conv_lhs =>
          arg 2
          rw [Finset.sum_comm]
      _ = divisibleDualObjective ξ p := by
        have hsum :
            (∑ i : Fin n, ξ i * ((m : ℝ) / (n : ℝ))) =
              ∑ i : Fin n, ((m : ℝ) / (n : ℝ)) * ξ i := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        simp only [divisibleDualObjective, hx.2.1, hx.2.2, mul_one]
        rw [hsum]
        ring
  have hwelfare :
      (∑ i : Fin n, ∑ g : Fin m, (α i * v i g) * x i g) =
        weightedWelfare v α x := by
    unfold weightedWelfare fractionalValue
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  calc
    divisibleDualObjective ξ p - weightedWelfare v α x =
        (∑ i : Fin n, ∑ g : Fin m, (ξ i + p g) * x i g) -
          (∑ i : Fin n, ∑ g : Fin m, (α i * v i g) * x i g) := by
            rw [hrev, hwelfare]
    _ = ∑ i : Fin n, ∑ g : Fin m,
          (ξ i + p g - α i * v i g) * x i g := by
            simp only [sub_mul, Finset.sum_sub_distrib]

/-- A positive assignment fraction is tight at any matching exact dual. -/
theorem divisible_tight_of_optimal_dual {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (hd : DualFeasible v α ξ p)
    (heq : divisibleDualObjective ξ p = weightedWelfare v α x)
    (i : Fin n) (g : Fin m) (hpos : x i g ≠ 0) :
    α i * v i g = ξ i + p g := by
  have hterm (j : Fin n) (h : Fin m) :
      0 ≤ (ξ j + p h - α j * v j h) * x j h :=
    mul_nonneg (sub_nonneg.mpr (hd j h)) (hx.1 j h)
  have hsum :
      (∑ j : Fin n, ∑ h : Fin m,
        (ξ j + p h - α j * v j h) * x j h) = 0 := by
    have hgap := divisible_dual_gap_eq v α ξ p x hx
    rw [heq, sub_self] at hgap
    exact hgap.symm
  have houter := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg (fun h _ => hterm j h))).mp hsum
    i (Finset.mem_univ i)
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg
    (fun h _ => hterm i h)).mp houter g (Finset.mem_univ g)
  have hxpos : 0 < x i g := lt_of_le_of_ne (hx.1 i g) (Ne.symm hpos)
  have hslack : ξ i + p g - α i * v i g = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exact False.elim (hpos h)
  linarith

/-- Exact primal-dual optimality places every positive pair in the
manuscript's supported recipient set. -/
theorem divisible_supportedFace_of_optimal_dual {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (hd : DualFeasible v α ξ p)
    (heq : divisibleDualObjective ξ p = weightedWelfare v α x) :
    IsSupportedFace v α ξ x := by
  intro i g hpos j
  have htight := divisible_tight_of_optimal_dual v α ξ p x hx hd heq i g hpos
  have hj := hd j g
  linarith

end FairDivision.FE
