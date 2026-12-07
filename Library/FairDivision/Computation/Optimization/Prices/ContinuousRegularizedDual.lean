import FairDivision.Computation.Optimization.Prices.RegularizedDualUnique
import FairDivision.Computation.Optimization.Duality.DualBoxUpper
import FairDivision.Computation.Optimization.Duality.DualBoxLower

/-!
# Continuous regularized dual selection

On a compact weight space, bounded feasible dual points form a continuous
compact correspondence. A positive quadratic penalty gives a unique
minimizer, which therefore varies continuously with the weights.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A continuous family of regularized boxed dual minimizers. -/
theorem exists_continuous_regularized_dual
    {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [T2Space Θ]
    {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hαcont : ∀ i, Continuous (fun θ => α θ i))
    (hαbound : ∀ θ i, 0 ≤ α θ i ∧ α θ i ≤ 1)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ z : Θ → DualPoint n m, Continuous z ∧
      ∀ θ, z θ ∈ dualFeasibleBox v (α θ) (dualBoxRadius v) ∧
        ∀ w ∈ dualFeasibleBox v (α θ) (dualBoxRadius v),
          regularizedDualObjective lam (z θ) ≤
            regularizedDualObjective lam w := by
  let Φ : Θ → Set (DualPoint n m) :=
    fun θ => dualFeasibleBox v (α θ) (dualBoxRadius v)
  let f : Θ → DualPoint n m → ℝ :=
    fun _ w => -regularizedDualObjective lam w
  have hf : Continuous (fun p : Θ × DualPoint n m => f p.1 p.2) := by
    exact ((regularizedDualObjective_continuous lam).comp
      continuous_snd).neg
  have hupper : UpperHemicontinuous Φ :=
    dualFeasibleBox_upperHemicontinuous v α hαcont (dualBoxRadius v)
  have hlower : LowerHemicontinuous Φ :=
    dualFeasibleBox_lowerHemicontinuous v α hαcont hαbound
  have hcompact : ∀ θ, IsCompact (Φ θ) := fun θ =>
    dualFeasibleBox_isCompact v (α θ) (dualBoxRadius v)
  have hnonempty : ∀ θ, (Φ θ).Nonempty := fun θ =>
    ⟨dualBoxCenter v, dualBoxCenter_mem v (α θ) (hαbound θ)⟩
  have hunique : ∀ θ, (Econlib.Optimization.argmax (f θ) (Φ θ)).Subsingleton :=
    fun θ => regularizedDual_argmax_subsingleton v (α θ)
      (dualBoxRadius v) lam hlam
  obtain ⟨z, hzcont, hzmax⟩ :=
    continuous_unique_argmax hf hupper hlower hcompact hnonempty hunique
  refine ⟨z, hzcont, ?_⟩
  intro θ
  refine ⟨(hzmax θ).1, ?_⟩
  intro w hw
  have h := (hzmax θ).2 hw
  dsimp [f] at h
  linarith

end FairDivision.Optimization
