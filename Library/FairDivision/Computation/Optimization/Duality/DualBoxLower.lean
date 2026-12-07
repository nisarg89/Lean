import FairDivision.Computation.Optimization.Duality.DualBoxRepair

/-!
# Lower hemicontinuity of the boxed dual correspondence

For each feasible point at a parameter, the repair map supplies feasible
points at nearby parameters and tends continuously to the original point.
This proves the lower hemicontinuity required by the selection theorem.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

open scoped Topology

/-- Repairing a fixed feasible point varies continuously with the new
weight parameter. -/
theorem repairDualPoint_continuous {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hα : ∀ i, Continuous (fun θ => α θ i))
    (θ : Θ) (z : DualPoint n m) :
    Continuous (fun θ' => repairDualPoint v α θ θ' z) := by
  let ε : Θ → ℝ := fun θ' => dualRhsDistance v α θ θ'
  have hε : Continuous ε := dualRhsDistance_continuous v α hα θ
  have hden (θ' : Θ) : 1 + ε θ' ≠ 0 := by
    have hnonneg := dualRhsDistance_nonneg v α θ θ'
    change 0 ≤ ε θ' at hnonneg
    linarith
  have hμ : Continuous (fun θ' => dualMixRatio (ε θ')) := by
    unfold dualMixRatio
    exact hε.div (continuous_const.add hε) hden
  unfold repairDualPoint
  exact ((continuous_const.sub hμ).smul continuous_const).add
    (hμ.smul continuous_const)

/-- Repairing at the original parameter returns the original point. -/
theorem repairDualPoint_self {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (θ : Θ) (z : DualPoint n m) :
    repairDualPoint v α θ θ z = z := by
  simp [repairDualPoint, dualMixRatio]

/-- The bounded dual feasible sets vary lower hemicontinuously with
continuous unit-bounded weights. -/
theorem dualFeasibleBox_lowerHemicontinuous
    {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hαcont : ∀ i, Continuous (fun θ => α θ i))
    (hαbound : ∀ θ i, 0 ≤ α θ i ∧ α θ i ≤ 1) :
    LowerHemicontinuous
      (fun θ => dualFeasibleBox v (α θ) (dualBoxRadius v)) := by
  rw [lowerHemicontinuous_iff]
  intro θ
  rw [lowerHemicontinuousAt_iff]
  intro U hU hnonempty
  obtain ⟨z, hz, hzU⟩ := hnonempty
  have hcont := repairDualPoint_continuous v α hαcont θ z
  have hevent : ∀ᶠ θ' in 𝓝 θ,
      repairDualPoint v α θ θ' z ∈ U := by
    have hmem : U ∈ 𝓝 (repairDualPoint v α θ θ z) := by
      rw [repairDualPoint_self]
      exact hU.mem_nhds hzU
    exact hcont.continuousAt.eventually hmem
  filter_upwards [hevent] with θ' hU'
  exact ⟨repairDualPoint v α θ θ' z,
    repairDualPoint_mem v α hαbound θ θ' z hz, hU'⟩

end FairDivision.Optimization
