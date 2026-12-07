import Mathlib

/-!
# Uniform completion by zero-valued dummy items

A basic finite transportation lemma for the padding reduction in the FE
manuscript. When the total row deficits equal the number of dummy columns,
assign the same fraction of each dummy item to an agent, proportional to that
agent's deficit. This is independent of the original values and allocations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Nonnegative row deficits whose sum is `d` can be filled by `d` dummy
columns: each dummy column sums to one, and row `i` receives its deficit. -/
theorem uniformDummyCompletion {n d : ℕ} (hd : 0 < d)
    (deficit : Fin n → ℝ) (hdef : ∀ i, 0 ≤ deficit i)
    (hsum : (∑ i : Fin n, deficit i) = d) :
    ∃ y : Fin n → Fin d → ℝ,
      (∀ i j, 0 ≤ y i j) ∧
      (∀ j, (∑ i : Fin n, y i j) = 1) ∧
      (∀ i, (∑ j : Fin d, y i j) = deficit i) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdNe : (d : ℝ) ≠ 0 := ne_of_gt hdR
  refine ⟨fun i _ => deficit i / (d : ℝ), ?_, ?_, ?_⟩
  · intro i j
    exact div_nonneg (hdef i) (le_of_lt hdR)
  · intro j
    simp only [← Finset.sum_div, hsum]
    exact div_self hdNe
  · intro i
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ (deficit i) hdNe

/-- A complete nonnegative fractional allocation gives no agent more than
one unit of any original item, hence no more than `m` units in total. -/
theorem fractionalRowMass_le_itemCount {n m : ℕ}
    (x : Fin n → Fin m → ℝ)
    (hx : ∀ i g, 0 ≤ x i g)
    (hcol : ∀ g, (∑ i : Fin n, x i g) = 1)
    (i : Fin n) : (∑ g : Fin m, x i g) ≤ m := by
  have hentry (g : Fin m) : x i g ≤ 1 := by
    have h := Finset.single_le_sum
      (fun j _ => hx j g) (Finset.mem_univ i)
    simpa only [hcol g] using h
  calc
    (∑ g : Fin m, x i g) ≤ ∑ _g : Fin m, (1 : ℝ) :=
      Finset.sum_le_sum (fun g _ => hentry g)
    _ = m := by simp

/-- The original fractional allocation has total mass equal to its item
count. -/
theorem totalFractionalMass {n m : ℕ}
    (x : Fin n → Fin m → ℝ)
    (hcol : ∀ g, (∑ i : Fin n, x i g) = 1) :
    (∑ i : Fin n, ∑ g : Fin m, x i g) = m := by
  rw [Finset.sum_comm]
  simp [hcol]

/-- Padding to `n*m` items leaves `m*(n-1)` dummy units to distribute. -/
theorem fractionalDeficitSum {n m : ℕ} (hn : 0 < n)
    (x : Fin n → Fin m → ℝ)
    (hcol : ∀ g, (∑ i : Fin n, x i g) = 1) :
    (∑ i : Fin n, ((m : ℝ) - ∑ g : Fin m, x i g)) =
      (m : ℝ) * ((n - 1 : ℕ) : ℝ) := by
  have htotal := totalFractionalMass x hcol
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn)
    linarith
  calc
    (∑ i : Fin n, ((m : ℝ) - ∑ g : Fin m, x i g)) =
        (n : ℝ) * m - m := by
      rw [Finset.sum_sub_distrib, htotal]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℝ) * ((n - 1 : ℕ) : ℝ) := by rw [hcast]; ring

/-- With at least two agents and one item, every complete nonnegative
fractional allocation can be extended by `m*(n-1)` dummy items to give every
agent exactly `m` units, while every dummy column remains complete. -/
theorem completeFractionalWithDummies {n m : ℕ}
    (hn : 1 < n) (hm : 0 < m)
    (x : Fin n → Fin m → ℝ)
    (hx : ∀ i g, 0 ≤ x i g)
    (hcol : ∀ g, (∑ i : Fin n, x i g) = 1) :
    ∃ y : Fin n → Fin (m * (n - 1)) → ℝ,
      (∀ i j, 0 ≤ y i j) ∧
      (∀ j, (∑ i : Fin n, y i j) = 1) ∧
      (∀ i, (∑ j : Fin (m * (n - 1)), y i j) =
        (m : ℝ) - ∑ g : Fin m, x i g) := by
  have hd : 0 < m * (n - 1) :=
    Nat.mul_pos hm (Nat.sub_pos_of_lt hn)
  have hdef (i : Fin n) : 0 ≤ (m : ℝ) - ∑ g : Fin m, x i g :=
    sub_nonneg.mpr (fractionalRowMass_le_itemCount x hx hcol i)
  have hsum : (∑ i : Fin n, ((m : ℝ) - ∑ g : Fin m, x i g)) =
      ((m * (n - 1) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul] using
      fractionalDeficitSum (lt_trans Nat.zero_lt_one hn) x hcol
  exact uniformDummyCompletion hd
    (fun i => (m : ℝ) - ∑ g : Fin m, x i g) hdef hsum

end FairDivision.FE
