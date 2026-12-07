import FairDivision.Computation.Optimization.Duality.DualShift

/-!
# Bounded exact duals when item count is divisible

All rows are short, so their optimal potentials are nonpositive. Shift the
largest one to zero. The shifted potentials have spread at most `2V`, and
tight assigned edges bound prices by `3V`.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Under exact divisibility every balanced bundle has zero extra mass. -/
theorem rowExtra_zero_of_divisible {n m : ℕ}
    (hdiv : n ∣ m) (A : Allocation n m) (hA : IsBalanced A)
    (i : Fin n) : rowExtra A i = 0 := by
  have hmod : m % n = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hu : upperSize n m = m / n := by
    simp [upperSize, hmod]
  have hcard : (bundle A i).card = m / n := by
    rcases hA i with h | h
    · exact h
    · simpa only [hu] using h
  simp [rowExtra, hcard]

/-- An exact optimal dual has an equivalent common-shift normalization
with potentials bounded by `2V` and prices by `3V`. -/
theorem exists_bounded_shift_of_exact {n m : ℕ} (hn : 0 < n)
    (hmn : n ≤ m) (hdiv : n ∣ m)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (hd : DualFeasible v α ξ p)
    (htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g)
    (hshort : ∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0)
    (V : ℝ) (hV : ∀ i g, |α i * v i g| ≤ V) :
    ∃ ξ' : Fin n → ℝ, ∃ p' : Fin m → ℝ,
      DualFeasible v α ξ' p' ∧
      balancedDualObjective ξ' p' = balancedDualObjective ξ p ∧
      (∀ i, |ξ' i| ≤ 2 * V) ∧
      ∀ g, |p' g| ≤ 3 * V := by
  obtain ⟨imax, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) ξ
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let c := ξ imax
  let ξ' := shiftedPotential ξ c
  let p' := shiftedPrice p c
  have hnonpos (i : Fin n) : ξ i ≤ 0 :=
    hshort i (rowExtra_zero_of_divisible hdiv A hA i)
  have hc (i : Fin n) : ξ i ≤ c := hmax i (Finset.mem_univ _)
  have htight' := shiftedTight v α ξ p c A htight
  refine ⟨ξ', p', shiftedDualFeasible v α ξ p c hd,
    balancedDualObjective_shift_exact hdiv ξ p c hnonpos hc, ?_, ?_⟩
  · intro i
    change |ξ i - ξ imax| ≤ 2 * V
    exact potential_diff_abs_le_two_bound hn hmn v α ξ p A hA hd
      htight V hV i imax
  · intro g
    have hg : g ∈ bundle A (A g) := by simp [bundle]
    have ht := htight' (A g) g hg
    have hxi := abs_le.mp
      (potential_diff_abs_le_two_bound hn hmn v α ξ p A hA hd
        htight V hV (A g) imax)
    have hvg := abs_le.mp (hV (A g) g)
    apply abs_le.mpr
    constructor <;> dsimp [ξ', p', shiftedPotential, shiftedPrice] at * <;> linarith

end FairDivision.Optimization
