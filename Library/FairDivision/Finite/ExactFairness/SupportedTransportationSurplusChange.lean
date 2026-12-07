import FairDivision.Finite.ExactFairness.SupportedTransportationImbalance
import FairDivision.Finite.ExactFairness.SupportedTransportationMeasure

/-!
# Surplus accounting for a supported path transfer

A transfer from a surplus source to a deficit sink reduces the total
row surplus by exactly its transfer amount. This is the telescoping
identity needed for the global L¹ correction bound.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A path transfer of `δ` from a surplus row to a deficit row reduces
the total row surplus by exactly `δ`. -/
theorem sum_rowSurplus_eq_sub_of_pathTransfer {n : ℕ}
    (K Z : Fin n → Fin n → ℝ) (start sink : Fin n) (δ : ℝ)
    (hneq : start ≠ sink)
    (hsurplus : 1 < rowMass K start)
    (hdeficit : rowMass K sink < 1)
    (hδ₀ : 0 ≤ δ)
    (hδs : δ ≤ rowMass K start - 1)
    (hδt : δ ≤ 1 - rowMass K sink)
    (hrow : ∀ a, rowMass Z a = rowMass K a +
      (if a = sink then δ else 0) -
      (if a = start then δ else 0)) :
    (∑ i : Fin n, rowSurplus Z i) =
      (∑ i : Fin n, rowSurplus K i) - δ := by
  have hpoint : ∀ i : Fin n,
      rowSurplus Z i = rowSurplus K i -
        (if i = start then δ else 0) := by
    intro i
    by_cases his : i = start
    · subst i
      have hZ : rowMass Z start = rowMass K start - δ := by
        have h := hrow start
        simp [hneq] at h
        linarith
      have hk : 0 ≤ rowMass K start - 1 := by linarith
      have hz : 0 ≤ rowMass Z start - 1 := by linarith
      dsimp [rowSurplus]
      rw [max_eq_left hz, max_eq_left hk]
      simp
      linarith
    · by_cases hit : i = sink
      · subst i
        have hZ : rowMass Z sink = rowMass K sink + δ := by
          have h := hrow sink
          simp [Ne.symm hneq] at h
          linarith
        have hk : rowMass K sink - 1 ≤ 0 := by linarith
        have hz : rowMass Z sink - 1 ≤ 0 := by linarith
        dsimp [rowSurplus]
        rw [max_eq_right hz, max_eq_right hk]
        simp [Ne.symm hneq]
      · have hZ : rowMass Z i = rowMass K i := by
          have h := hrow i
          simp [his, hit] at h
          exact h
        simp [rowSurplus, hZ, his]
  calc
    (∑ i : Fin n, rowSurplus Z i) =
        ∑ i : Fin n, (rowSurplus K i -
          (if i = start then δ else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hpoint i
    _ = (∑ i : Fin n, rowSurplus K i) - δ := by
          rw [Finset.sum_sub_distrib]
          simp

end FairDivision.Finite
