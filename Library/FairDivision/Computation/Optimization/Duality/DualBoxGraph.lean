import FairDivision.Computation.Optimization.Duality.DualBox

/-!
# Closed graph of the parametric boxed dual

The box is fixed and every dual inequality has a continuous right-hand
side when welfare weights vary continuously.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The boxed feasible correspondence has a closed graph whenever each
weight coordinate varies continuously. -/
theorem dualFeasibleBox_closedGraph {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ) (hα : ∀ i, Continuous (fun θ => α θ i))
    (M : ℝ) :
    IsClosed {q : Θ × DualPoint n m |
      q.2 ∈ dualFeasibleBox v (α q.1) M} := by
  let X := Θ × DualPoint n m
  have hξ (i : Fin n) : Continuous (fun q : X => q.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hp (g : Fin m) : Continuous (fun q : X => q.2.2 g) :=
    (continuous_apply g).comp (continuous_snd.comp continuous_snd)
  have hweight (i : Fin n) (g : Fin m) :
      Continuous (fun q : X => α q.1 i * v i g) :=
    ((hα i).comp continuous_fst).mul continuous_const
  have hsum (i : Fin n) (g : Fin m) :
      Continuous (fun q : X => q.2.1 i + q.2.2 g) :=
    (hξ i).add (hp g)
  have hboxξ : IsClosed {q : X | ∀ i, |q.2.1 i| ≤ M} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun i : Fin n =>
        isClosed_le (hξ i).abs continuous_const)
  have hboxp : IsClosed {q : X | ∀ g, |q.2.2 g| ≤ M} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun g : Fin m =>
        isClosed_le (hp g).abs continuous_const)
  have hdual : IsClosed {q : X | ∀ i g,
      α q.1 i * v i g ≤ q.2.1 i + q.2.2 g} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun i : Fin n =>
        isClosed_iInter fun g : Fin m =>
          isClosed_le (hweight i g) (hsum i g))
  have heq : {q : X | q.2 ∈ dualFeasibleBox v (α q.1) M} =
      {q : X | ∀ i, |q.2.1 i| ≤ M} ∩
      {q : X | ∀ g, |q.2.2 g| ≤ M} ∩
      {q : X | ∀ i g,
        α q.1 i * v i g ≤ q.2.1 i + q.2.2 g} := by
    ext q
    simp only [dualFeasibleBox, DualFeasible, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (hboxξ.inter hboxp).inter hdual

end FairDivision.Optimization
