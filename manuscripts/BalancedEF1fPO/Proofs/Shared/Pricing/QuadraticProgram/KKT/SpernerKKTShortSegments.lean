import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTOptimalityCone
import Mathlib.Data.Fintype.Lattice

/-!
# Short feasible segments in a finite active cone

For a feasible point of finitely many affine halfspaces, every direction
respecting all tight rows remains feasible for a sufficiently short
positive step. The proof chooses a positive step limit for each slack row,
then a global finite minimum. `Option R` supplies a nonempty index even
when the row type is empty.

Together with `finite_diagonal_kkt_of_optimal_of_short_segments`, this
removes the geometric premise from finite diagonal QP KKT necessity.
This theorem compiles as part of the real KKT necessity chain.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every active-cone direction admits arbitrarily short feasible
positive perturbations. The active set contains exactly the tight rows. -/
theorem finite_affine_short_feasible_segments
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (A : R → V → ℝ) (b : R → ℝ) (y d : V → ℝ)
    (active : Finset R)
    (hfeasible : ∀ r, b r ≤ ∑ j : V, A r j * y j)
    (hactive : ∀ r, r ∈ active ↔
      (∑ j : V, A r j * y j) = b r)
    (hd : ∀ r ∈ active, 0 ≤ ∑ j : V, A r j * d j) :
    ∀ ε : ℝ, 0 < ε →
      ∃ t : ℝ, 0 < t ∧ t < ε ∧
        ∀ r, b r ≤ ∑ j : V, A r j * (y j + t * d j) := by
  classical
  let Y : R → ℝ := fun r => ∑ j : V, A r j * y j
  let D : R → ℝ := fun r => ∑ j : V, A r j * d j
  have hline (r : R) (t : ℝ) :
      (∑ j : V, A r j * (y j + t * d j)) = Y r + t * D r := by
    calc
      (∑ j : V, A r j * (y j + t * d j)) =
          ∑ j : V, (A r j * y j + t * (A r j * d j)) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = Y r + t * D r := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
  have hlocal (r : R) :
      ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → t < δ → b r ≤ Y r + t * D r := by
    by_cases hr : r ∈ active
    · refine ⟨1, by norm_num, ?_⟩
      intro t ht _
      have htight : Y r = b r := (hactive r).mp hr
      have hderiv : 0 ≤ D r := hd r hr
      nlinarith [mul_nonneg ht hderiv]
    · have hne : Y r ≠ b r := by
        intro heq
        exact hr ((hactive r).mpr heq)
      have hstrict : b r < Y r :=
        lt_of_le_of_ne (hfeasible r) (Ne.symm hne)
      let δ : ℝ := (Y r - b r) / (|D r| + 1)
      have hden : 0 < |D r| + 1 := by
        have := abs_nonneg (D r)
        linarith
      have hδ : 0 < δ :=
        div_pos (sub_pos.mpr hstrict) hden
      refine ⟨δ, hδ, ?_⟩
      intro t ht htδ
      have hratio : t * (|D r| + 1) < Y r - b r :=
        (lt_div_iff₀ hden).mp htδ
      have hlow : -|D r| ≤ D r := neg_abs_le _
      have hproduct : -(t * |D r|) ≤ t * D r := by
        nlinarith [mul_nonneg ht (show 0 ≤ D r + |D r| by linarith)]
      nlinarith
  choose δ hδ using hlocal
  let f : Option R → ℝ
    | none => 1
    | some r => δ r
  obtain ⟨o, hmin⟩ := Finite.exists_min f
  let δ₀ : ℝ := f o
  have hδ₀ : 0 < δ₀ := by
    cases o with
    | none => simp [δ₀, f]
    | some r => exact (hδ r).1
  intro ε hε
  let t : ℝ := min ε δ₀ / 2
  have ht : 0 < t := by
    dsimp [t]
    exact half_pos (lt_min hε hδ₀)
  have htε : t < ε := by
    dsimp [t]
    have hminpos : 0 < min ε δ₀ := lt_min hε hδ₀
    have hleft := min_le_left ε δ₀
    linarith
  have htδ₀ : t < δ₀ := by
    dsimp [t]
    have hminpos : 0 < min ε δ₀ := lt_min hε hδ₀
    have hright := min_le_right ε δ₀
    linarith
  refine ⟨t, ht, htε, ?_⟩
  intro r
  rw [hline]
  have hδr : δ₀ ≤ δ r := hmin (some r)
  exact (hδ r).2 t (le_of_lt ht) (lt_of_lt_of_le htδ₀ hδr)

end FairDivision.FE
