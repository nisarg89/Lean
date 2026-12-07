import FairDivision.Computation.Optimization.Duality.DualRhsDistance

/-!
# Continuous repair of a boxed dual feasible point

Mix a point feasible at one parameter with the uniformly strict box center.
The mixing fraction is chosen so its one-unit strict margin exactly pays
for the total change in all right-hand sides.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Repair a boxed dual point after changing welfare weights. -/
noncomputable def repairDualPoint {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (θ θ' : Θ) (z : DualPoint n m) : DualPoint n m :=
  let μ := dualMixRatio (dualRhsDistance v α θ θ')
  (1 - μ) • z + μ • dualBoxCenter v

/-- The repaired point is feasible at the new weights. -/
theorem repairDualPoint_mem {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (hα : ∀ θ i, 0 ≤ α θ i ∧ α θ i ≤ 1)
    (θ θ' : Θ) (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox v (α θ) (dualBoxRadius v)) :
    repairDualPoint v α θ θ' z ∈
      dualFeasibleBox v (α θ') (dualBoxRadius v) := by
  let ε := dualRhsDistance v α θ θ'
  let μ := dualMixRatio ε
  have hε : 0 ≤ ε := dualRhsDistance_nonneg v α θ θ'
  have hμ0 : 0 ≤ μ := dualMixRatio_nonneg ε hε
  have hμ1 : μ ≤ 1 := dualMixRatio_le_one ε hε
  have hbalance : (1 - μ) * ε = μ := dualMixRatio_balance ε hε
  have hbase := (dualFeasibleBox_convex v (α θ)
    (dualBoxRadius v)) hz (dualBoxCenter_mem v (α θ) (hα θ))
    (a := 1 - μ) (b := μ) (by linarith) hμ0 (by ring)
  have hrepr : repairDualPoint v α θ θ' z =
      (1 - μ) • z + μ • dualBoxCenter v := rfl
  rw [hrepr]
  obtain ⟨hboxξ, hboxp, _⟩ := hbase
  refine ⟨hboxξ, hboxp, ?_⟩
  intro i g
  have hdelta :
      α θ' i * v i g - ε ≤ α θ i * v i g := by
    have h := (abs_le.mp
      (dualRhsDistance_term_le v α θ θ' i g)).2
    change α θ' i * v i g - α θ i * v i g ≤ ε at h
    linarith
  have hzedge := hz.2.2 i g
  have hc := dualBoxCenter_margin v (α θ') (hα θ') i g
  have h1 : (1 - μ) * (α θ' i * v i g - ε) ≤
      (1 - μ) * (z.1 i + z.2 g) :=
    mul_le_mul_of_nonneg_left (hdelta.trans hzedge) (by linarith)
  have h2 : μ * (α θ' i * v i g + 1) ≤
      μ * ((dualBoxCenter v).1 i + (dualBoxCenter v).2 g) :=
    mul_le_mul_of_nonneg_left hc hμ0
  have hid : α θ' i * v i g =
      (1 - μ) * (α θ' i * v i g - ε) +
        μ * (α θ' i * v i g + 1) := by
    nlinarith [hbalance]
  have hineq : α θ' i * v i g ≤
      ((1 - μ) * z.1 i + μ * (dualBoxCenter v).1 i) +
        ((1 - μ) * z.2 g + μ * (dualBoxCenter v).2 g) := by
    calc
      α θ' i * v i g =
          (1 - μ) * (α θ' i * v i g - ε) +
            μ * (α θ' i * v i g + 1) := hid
      _ ≤ (1 - μ) * (z.1 i + z.2 g) +
            μ * ((dualBoxCenter v).1 i + (dualBoxCenter v).2 g) :=
          add_le_add h1 h2
      _ = _ := by ring
  simpa [Prod.smul_mk, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul] using hineq

end FairDivision.Optimization
