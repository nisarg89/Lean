import Mathlib

/-!
# Exact common-point recovery from computational KKM labels

The manuscript's computational KKM lemma runs a Sperner/End-of-Line search
and then a rational LP. This file isolates the final logical step: a fully
labeled small simplex gives a feasible near-coincident LP point; a uniform
positive optimum gap forces an optimal solution to have coincidence `t=0`.
The actual Sperner reduction, LP solver, and bit bound are separate targets.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The LP feasibility conditions used after a fully labeled Sperner cell.
`Q i` is the returned rational polyhedron, with a common padded auxiliary
type, and `a i` is the simplex point chosen within its projection. -/
def CommonLabelFeasible {n : ℕ} {Aux : Type*}
    (Q : Fin n → (Fin n → ℚ) → Aux → Prop)
    (a : Fin n → Fin n → ℚ) (z : Fin n → Aux) (t : ℚ) : Prop :=
  0 ≤ t ∧ (∀ i, Q i (a i) (z i)) ∧
    ∀ i j k, |a i k - a j k| ≤ t

/-- At objective zero, all projected polyhedron points coincide. -/
theorem commonLabelFeasible_zero {n : ℕ} {Aux : Type*}
    (Q : Fin n → (Fin n → ℚ) → Aux → Prop)
    (a : Fin n → Fin n → ℚ) (z : Fin n → Aux)
    (h : CommonLabelFeasible Q a z 0) :
    ∀ i j, a i = a j := by
  intro i j
  funext k
  have hclose := h.2.2 i j k
  have habs : |a i k - a j k| = 0 := le_antisymm hclose (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- The manuscript's final computational-KKM recovery implication, with
its algorithmic and rational-LP premises made explicit. -/
theorem common_point_of_optimum_gap {n : ℕ} {Aux W : Type*}
    (hn : 0 < n)
    (Q : Fin n → (Fin n → ℚ) → Aux → Prop)
    (witness : Fin n → W)
    (Valid : Fin n → W → (Fin n → ℚ) → Prop)
    (hsound : ∀ i w z, Q i w z → Valid i (witness i) w)
    (δ γ : ℚ) (hsmall : δ < γ)
    (a₀ : Fin n → Fin n → ℚ) (z₀ : Fin n → Aux)
    (hnear : CommonLabelFeasible Q a₀ z₀ δ)
    (hopt : ∃ a : Fin n → Fin n → ℚ,
      ∃ z : Fin n → Aux, ∃ t : ℚ,
        CommonLabelFeasible Q a z t ∧
        (∀ a' z' t', CommonLabelFeasible Q a' z' t' → t ≤ t') ∧
        (t = 0 ∨ γ ≤ t)) :
    ∃ w : Fin n → ℚ, ∀ i, Valid i (witness i) w := by
  obtain ⟨a, z, t, hfeas, hminimal, hgap⟩ := hopt
  have ht : t = 0 := by
    rcases hgap with hz | hpos
    · exact hz
    · have hle : t ≤ δ := hminimal a₀ z₀ δ hnear
      linarith
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨a i₀, ?_⟩
  intro i
  have heq : a i = a i₀ := commonLabelFeasible_zero Q a z (ht ▸ hfeas) i i₀
  rw [← heq]
  exact hsound i (a i) (z i) (hfeas.2.1 i)

end FairDivision.FE
