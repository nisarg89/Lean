import FairDivision.Computation.Optimization.Convexity.PotentialSpread

/-!
# Short and long rows in a nonexact balanced allocation

A positive remainder forces some agent to have the floor quota and another
to have one extra item. The total number of items proves both facts.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Zero extra row mass means the bundle has the floor cardinality. -/
theorem card_eq_floor_of_rowExtra_zero {n m : ℕ}
    (A : Allocation n m) (i : Fin n)
    (h : rowExtra A i = 0) :
    (bundle A i).card = m / n := by
  unfold rowExtra at h
  have hreal : ((bundle A i).card : ℝ) = ((m / n : ℕ) : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- One extra row item means the bundle has cardinality floor plus one. -/
theorem card_eq_succ_floor_of_rowExtra_one {n m : ℕ}
    (A : Allocation n m) (i : Fin n)
    (h : rowExtra A i = 1) :
    (bundle A i).card = m / n + 1 := by
  unfold rowExtra at h
  have hreal : ((bundle A i).card : ℝ) =
      ((m / n : ℕ) : ℝ) + 1 := by
    linarith
  exact_mod_cast hreal

/-- A positive remainder guarantees a long bundle. -/
theorem exists_long_row {n m : ℕ} (hn : 0 < n)
    (hrem : 0 < m % n) (A : Allocation n m) (hA : IsBalanced A) :
    ∃ i : Fin n, rowExtra A i = 1 := by
  by_contra h
  have hall (i : Fin n) : rowExtra A i = 0 := by
    rcases rowExtra_zero_or_one A hA i with hzero | hone
    · exact hzero
    · exact False.elim (h ⟨i, hone⟩)
  have hcard (i : Fin n) : (bundle A i).card = m / n :=
    card_eq_floor_of_rowExtra_zero A i (hall i)
  have hsum : (∑ i : Fin n, (bundle A i).card) = n * (m / n) := by
    simp [hcard]
  have htotal := sum_bundle_card A
  have hm : m = n * (m / n) := (sum_bundle_card A).symm.trans hsum
  have hmod := Nat.mod_add_div m n
  omega

/-- A positive remainder also leaves a short bundle. -/
theorem exists_short_row {n m : ℕ} (hn : 0 < n)
    (hrem : 0 < m % n) (A : Allocation n m) (hA : IsBalanced A) :
    ∃ i : Fin n, rowExtra A i = 0 := by
  by_contra h
  have hall (i : Fin n) : rowExtra A i = 1 := by
    rcases rowExtra_zero_or_one A hA i with hzero | hone
    · exact False.elim (h ⟨i, hzero⟩)
    · exact hone
  have hcard (i : Fin n) : (bundle A i).card = m / n + 1 :=
    card_eq_succ_floor_of_rowExtra_one A i (hall i)
  have hsum : (∑ i : Fin n, (bundle A i).card) =
      n * (m / n + 1) := by
    simp [hcard]
  have htotal := sum_bundle_card A
  have hm : m = n * (m / n + 1) := (sum_bundle_card A).symm.trans hsum
  simp only [Nat.mul_add, mul_one] at hm
  have hmod := Nat.mod_add_div m n
  have hmodlt := Nat.mod_lt m hn
  omega

end FairDivision.Optimization
