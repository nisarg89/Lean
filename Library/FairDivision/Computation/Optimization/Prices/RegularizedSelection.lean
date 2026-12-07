import Econlib.Optimization.MaximumTheorem
import Econlib.Math.Topology.ContinuousSelection

/-!
# Continuous unique optimization and regularization error

This packages the imported Berge and unique-selection theorems in the form
needed by the FE manuscript. The manuscript-specific dual feasible set,
strict convexity, and uniform norm bound still need to be proved.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A jointly continuous objective has a continuous choice of its unique
maximizer when the feasible correspondence satisfies Berge's hypotheses. -/
theorem continuous_unique_argmax {Θ X : Type*}
    [TopologicalSpace Θ] [TopologicalSpace X] [T2Space X]
    {f : Θ → X → ℝ} {Φ : Θ → Set X}
    (hf : Continuous (fun p : Θ × X => f p.1 p.2))
    (hupper : UpperHemicontinuous Φ)
    (hlower : LowerHemicontinuous Φ)
    (hcompact : ∀ θ, IsCompact (Φ θ))
    (hnonempty : ∀ θ, (Φ θ).Nonempty)
    (hunique : ∀ θ, (Econlib.Optimization.argmax (f θ) (Φ θ)).Subsingleton) :
    ∃ g : Θ → X, Continuous g ∧
      ∀ θ, g θ ∈ Econlib.Optimization.argmax (f θ) (Φ θ) := by
  apply (Econlib.Optimization.argmax_upperHemicontinuous
    hf hupper hlower hcompact hnonempty).exists_continuous_selection
  · intro θ
    exact Econlib.Optimization.argmax_nonempty (hcompact θ)
      (hnonempty θ) (by
        exact (hf.comp (Continuous.prodMk_right θ)).continuousOn)
  · exact hunique

/-- The regularized optimizer is within `lam C` of the unregularized optimum
when an exact optimizer has penalty at most `C`. -/
theorem regularized_objective_gap
    {X : Type*} (objective penalty : X → ℝ) (lam C : ℝ)
    (hlam : 0 ≤ lam) (hpenalty : ∀ x, 0 ≤ penalty x)
    (xreg xopt : X)
    (hreg : objective xreg + lam * penalty xreg ≤
      objective xopt + lam * penalty xopt)
    (hbound : penalty xopt ≤ C) :
    objective xreg - objective xopt ≤ lam * C := by
  have hpreg : 0 ≤ lam * penalty xreg := mul_nonneg hlam (hpenalty xreg)
  have hpopt : lam * penalty xopt ≤ lam * C :=
    mul_le_mul_of_nonneg_left hbound hlam
  linarith

end FairDivision.Optimization
