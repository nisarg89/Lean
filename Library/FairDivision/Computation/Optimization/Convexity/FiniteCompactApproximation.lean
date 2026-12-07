import FairDivision.Computation.Optimization.Convexity.FiniteTolerance
import Mathlib.Topology.Order.Compact

/-!
# A finite family of compact approximate witness sets

The KKM witnesses include a tuple of allocations from a finite type.
Their tuple may vary with the regularization parameter. This lemma
selects one tuple whose compact parameter set contains an exact zero
of the continuous nonnegative gap.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_zero_in_finite_compact_family
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (gap : ι → X → ℝ)
    (hCont : ∀ i, Continuous (gap i))
    (hNonneg : ∀ i x, x ∈ K i → 0 ≤ gap i x)
    (hApprox : ∀ ε : ℝ, 0 < ε →
      ∃ i x, x ∈ K i ∧ gap i x ≤ ε) :
    ∃ i x, x ∈ K i ∧ gap i x = 0 := by
  classical
  obtain ⟨i₀, x₀, hx₀, _⟩ := hApprox 1 one_pos
  let P : ι → Prop := fun i => (K i).Nonempty
  have hMin (i : ι) (hi : P i) :
      ∃ x ∈ K i, ∀ y ∈ K i, gap i x ≤ gap i y := by
    obtain ⟨x, hx, hxmin⟩ :=
      (hK i).exists_isMinOn hi (hCont i).continuousOn
    exact ⟨x, hx, hxmin⟩
  let pick (i : ι) : X :=
    if hi : P i then (hMin i hi).choose else x₀
  let r (i : ι) : ℝ := gap i (pick i)
  have hPick (i : ι) (hi : P i) :
      pick i ∈ K i ∧ ∀ y ∈ K i, gap i (pick i) ≤ gap i y := by
    simp only [pick, dif_pos hi]
    exact (hMin i hi).choose_spec
  have hApproxScalar : ∀ ε : ℝ, 0 < ε →
      ∃ i : ι, P i ∧ r i ≤ ε := by
    intro ε hε
    obtain ⟨i, x, hx, hgap⟩ := hApprox ε hε
    refine ⟨i, ⟨x, hx⟩, ?_⟩
    have hle := (hPick i ⟨x, hx⟩).2 x hx
    exact le_trans hle hgap
  obtain ⟨i, hi, hri⟩ :=
    finite_approximation_becomes_exact P r hApproxScalar
  have hx := (hPick i hi).1
  have h0 := hNonneg i (pick i) hx
  exact ⟨i, pick i, hx, le_antisymm hri h0⟩

end FairDivision.Optimization
