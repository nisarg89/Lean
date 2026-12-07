import ArithmeticPrograms.WordPrograms.UniformValueBound

/-!
# Compact feasible boxes for the balanced dual

A single box contains an exact optimum at every simplex weight. This module
defines its feasible part and proves compactness and nonemptiness; continuity
of the parametric correspondence is a separate step.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Row potentials and item prices as one finite-dimensional point. -/
abbrev DualPoint (n m : ℕ) := (Fin n → ℝ) × (Fin m → ℝ)

/-- Feasible price-potential pairs inside a common coordinate box. -/
def dualFeasibleBox {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) (M : ℝ) :
    Set (DualPoint n m) :=
  {z | (∀ i, |z.1 i| ≤ M) ∧
       (∀ g, |z.2 g| ≤ M) ∧
       DualFeasible v α z.1 z.2}

/-- The feasible part of a finite dual box is closed. -/
theorem dualFeasibleBox_isClosed {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) (M : ℝ) :
    IsClosed (dualFeasibleBox v α M) := by
  let X := DualPoint n m
  have hξ (i : Fin n) : Continuous (fun z : X => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hp (g : Fin m) : Continuous (fun z : X => z.2 g) :=
    (continuous_apply g).comp continuous_snd
  have hboxξ : IsClosed {z : X | ∀ i, |z.1 i| ≤ M} := by
    simpa only [Set.setOf_forall] using
      (isClosed_iInter fun i : Fin n =>
        isClosed_le (hξ i).abs continuous_const)
  have hboxp : IsClosed {z : X | ∀ g, |z.2 g| ≤ M} := by
    simpa only [Set.setOf_forall] using
      (isClosed_iInter fun g : Fin m =>
        isClosed_le (hp g).abs continuous_const)
  have hsum (i : Fin n) (g : Fin m) :
      Continuous (fun z : X => z.1 i + z.2 g) := by
    exact (hξ i).add (hp g)
  have hdual : IsClosed {z : X | ∀ i g,
      α i * v i g ≤ z.1 i + z.2 g} := by
    simpa only [Set.setOf_forall] using
      (isClosed_iInter fun i : Fin n =>
        isClosed_iInter fun g : Fin m =>
          isClosed_le continuous_const (hsum i g))
  have heq : dualFeasibleBox v α M =
      {z : X | ∀ i, |z.1 i| ≤ M} ∩
      {z : X | ∀ g, |z.2 g| ≤ M} ∩
      {z : X | ∀ i g, α i * v i g ≤ z.1 i + z.2 g} := by
    ext z
    simp only [dualFeasibleBox, DualFeasible, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (hboxξ.inter hboxp).inter hdual

/-- The feasible part of a finite dual box is compact. -/
theorem dualFeasibleBox_isCompact {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) (M : ℝ) :
    IsCompact (dualFeasibleBox v α M) := by
  let lo : DualPoint n m := (fun _ => -M, fun _ => -M)
  let hi : DualPoint n m := (fun _ => M, fun _ => M)
  have hsub : dualFeasibleBox v α M ⊆ Set.Icc lo hi := by
    intro z hz
    obtain ⟨hξ, hp, _⟩ := hz
    constructor
    · constructor
      · intro i
        exact (abs_le.mp (hξ i)).1
      · intro g
        exact (abs_le.mp (hp g)).1
    · constructor
      · intro i
        exact (abs_le.mp (hξ i)).2
      · intro g
        exact (abs_le.mp (hp g)).2
  exact isCompact_Icc.of_isClosed_subset
    (dualFeasibleBox_isClosed v α M) hsub

/-- A uniformly strict feasible point lies inside the box with radius
`4V+1`, where `V` bounds all weighted singleton values. -/
theorem dualFeasibleBox_nonempty {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (V : ℝ) (hVnonneg : 0 ≤ V)
    (hV : ∀ i g, |α i * v i g| ≤ V) :
    (dualFeasibleBox v α (4 * V + 1)).Nonempty := by
  let M := 4 * V + 1
  let z : DualPoint n m := (fun _ => M / 2, fun _ => M / 2)
  have hMpos : 0 < M := by dsimp [M]; linarith
  refine ⟨z, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change |M / 2| ≤ M
    rw [abs_of_nonneg (by linarith : 0 ≤ M / 2)]
    linarith
  · intro g
    change |M / 2| ≤ M
    rw [abs_of_nonneg (by linarith : 0 ≤ M / 2)]
    linarith
  · intro i g
    have hv := (abs_le.mp (hV i g)).2
    change α i * v i g ≤ M / 2 + M / 2
    dsimp [M]
    linarith

end FairDivision.Optimization
