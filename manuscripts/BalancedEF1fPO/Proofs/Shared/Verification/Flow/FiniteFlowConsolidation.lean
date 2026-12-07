import FairDivision.Computation.Optimization.Flow.FlowConsolidation

/-!
# Finite-slack consolidation for FE PPAD membership

This is the manuscript's Section 4 reuse of the Section 3 acyclic-flow
argument. The common spending interval gives each comparison an error
`3δ`; subtracting `4δ` in the flow restores a strict potential order.
A minimum-divergence witness for every label then yields one allocation
whose weighted fairness residuals are all at most `γ αᵢ + 4δ`.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The finite-slack fairness flow at a fixed common weight vector. -/
def shiftedFairnessFlow {n : ℕ} {W : Type*}
    (α : Fin n → ℝ) (f : W → Fin n → Fin n → ℝ)
    (γ δ : ℝ) (X : W) (i j : Fin n) : ℝ :=
  if i = j then 0 else
    max (α i * f X i j + γ * (α j - α i) - 4 * δ) 0

theorem shiftedFairnessFlow_nonneg {n : ℕ} {W : Type*}
    (α : Fin n → ℝ) (f : W → Fin n → Fin n → ℝ)
    (γ δ : ℝ) (X : W) (i j : Fin n) :
    0 ≤ shiftedFairnessFlow α f γ δ X i j := by
  unfold shiftedFairnessFlow
  split_ifs
  · exact le_refl 0
  · exact le_max_right _ _

/-- With the common interval estimate, every positive shifted flow
strictly raises the potential `βᵢ + γαᵢ`. -/
theorem shiftedFairnessFlow_increases_potential {n : ℕ} {W : Type*}
    (α β : Fin n → ℝ) (f : W → Fin n → Fin n → ℝ)
    (γ δ : ℝ) (hδ : 0 ≤ δ)
    (X : W) (i j : Fin n)
    (hbound : α i * f X i j ≤ β j - β i + 3 * δ)
    (hpos : 0 < shiftedFairnessFlow α f γ δ X i j) :
    β i + γ * α i < β j + γ * α j := by
  have hij : i ≠ j := by
    intro heq
    subst j
    simp [shiftedFairnessFlow] at hpos
  have harg : 0 < α i * f X i j +
      γ * (α j - α i) - 4 * δ := by
    simpa [shiftedFairnessFlow, hij] using hpos
  linarith

/-- One common label point with a minimum-divergence witness per agent
has a single witness satisfying all finite-slack residual bounds. -/
theorem exists_finite_slack_witness {n : ℕ} {W : Type*}
    (hn : 0 < n) (B : Fin n → W)
    (α β : Fin n → ℝ) (f : W → Fin n → Fin n → ℝ)
    (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hα : ∀ i, 0 ≤ α i)
    (hinterval : ∀ a i j,
      α i * f (B a) i j ≤ β j - β i + 3 * δ)
    (hmin : ∀ a k,
      orderedFlowDivergence (shiftedFairnessFlow α f γ δ)
        (B a) a ≤
      orderedFlowDivergence (shiftedFairnessFlow α f γ δ)
        (B a) k) :
    ∃ a : Fin n, ∀ i j,
      α i * f (B a) i j ≤ γ * α i + 4 * δ := by
  obtain ⟨a, hzero⟩ := exists_zero_ordered_flow_witness hn
    (fun a : Fin n => a)
    (fun a i j => shiftedFairnessFlow α f γ δ (B a) i j)
    (fun i => β i + γ * α i)
    (fun a i j => shiftedFairnessFlow_nonneg α f γ δ (B a) i j)
    (fun a i j hpos => shiftedFairnessFlow_increases_potential
      α β f γ δ hδ (B a) i j (hinterval a i j) hpos)
    hmin
  refine ⟨a, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    have h := hinterval a i i
    have hγnonneg := mul_nonneg hγ (hα i)
    linarith
  · have hf := hzero i j
    have harg : α i * f (B a) i j +
        γ * (α j - α i) - 4 * δ ≤ 0 := by
      have hmax : max (α i * f (B a) i j +
          γ * (α j - α i) - 4 * δ) 0 = 0 := by
        simpa [shiftedFairnessFlow, hij] using hf
      exact (max_eq_right_iff.mp hmax)
    have hγj := mul_nonneg hγ (hα j)
    linarith

end FairDivision.FE
