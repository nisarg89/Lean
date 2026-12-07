import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotMax
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQP
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalShiftedLabel

/-!
# Exact rational FE label query from instance-derived QP and signed slots

A query stores the output of the manuscript's exact rational quadratic
program and integral signed-slot maximum-cost flow. The data are tied to
the valuation table and the rational query weight. The label is then the
first rational minimum of the exact shifted divergences.

This is a mathematical soundness interface. The exact score-prefix
representation and finite signed-slot optimum are proved in
`SpernerSignedSlotBridge` and `SpernerSignedSlotMax`. Rational QP existence,
its active-set/dual certificates, and polynomial-time implementations remain
separate obligations. Its focused axiom audit has compiled.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The two exact optimization outputs at one rational weight query. -/
structure SpernerRationalLabelQuery {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (w : Fin n → ℚ) where
  dual : SpernerRationalQPPoint n m
  dualOptimal : IsSpernerRationalQPOptimum v
    (spernerRationalWeight n rho w) M₀ lam dual
  slots : SpernerSignedSlotAssignment n m
  slotsFeasible : slots.Feasible dual.price
  slotsMax : ∀ T : SpernerSignedSlotAssignment n m,
    T.Feasible dual.price →
      spernerSignedSlotScore v (spernerRationalWeight n rho w)
        dual.price eps T ≤
      spernerSignedSlotScore v (spernerRationalWeight n rho w)
        dual.price eps slots

/-- The integral signed-slot output projects to a balanced allocation. -/
def SpernerRationalLabelQuery.allocation {n m : ℕ}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ}
    (Q : SpernerRationalLabelQuery v rho eps lam M₀ w) :
    BalancedAllocation n m :=
  ⟨Q.slots.allocation, Q.slotsFeasible.2.2⟩

/-- The deterministic label computed from the exact rational outputs. -/
def SpernerRationalLabelQuery.label {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ}
    (gamma delta : ℚ)
    (Q : SpernerRationalLabelQuery v rho eps lam M₀ w) : Fin n :=
  spernerRationalShiftedLabel hn hmn v rho gamma delta w Q.allocation

/-- The queried dual variables satisfy the manuscript's rational QP box. -/
theorem SpernerRationalLabelQuery.price_bound {n m : ℕ}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ}
    (Q : SpernerRationalLabelQuery v rho eps lam M₀ w)
    (g : Fin m) : |Q.dual.price g| ≤ M₀ :=
  Q.dualOptimal.1.2.2.1 g

/-- The exact rational QP output is dual-feasible over reals at the
embedded query, independent of how the QP solver was implemented. -/
theorem SpernerRationalLabelQuery.realDualFeasible {n m : ℕ}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ}
    (Q : SpernerRationalLabelQuery v rho eps lam M₀ w) :
    ((fun i => (Q.dual.xi i : ℝ)),
      fun g => (Q.dual.price g : ℝ)) ∈
      dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (spernerRationalWeight n rho w i : ℝ))
        (M₀ : ℝ) :=
  spernerRationalQPFeasible_realDual v
    (spernerRationalWeight n rho w) M₀ Q.dual Q.dualOptimal.1

/-- At nonnegative perturbation, an optimal signed-slot assignment
maximizes exactly the manuscript's perturbed balanced score. -/
theorem SpernerRationalLabelQuery.scoreMax {n m : ℕ}
    {v : Fin n → Fin m → ℚ} {rho eps lam M₀ : ℚ}
    {w : Fin n → ℚ}
    (Q : SpernerRationalLabelQuery v rho eps lam M₀ w)
    (heps : 0 ≤ eps) :
    IsScoreMax (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ))
      (fun g => (Q.dual.price g : ℝ)) (eps : ℝ)
      Q.allocation.1 := by
  exact spernerSignedSlot_max_implies_scoreMax v
    (spernerRationalWeight n rho w) Q.dual.price eps
    (spernerSlotPrefixBridge_of_nonneg v
      (spernerRationalWeight n rho w) Q.dual.price eps heps)
    Q.slots Q.slotsFeasible Q.slotsMax

/-- The exact rational query has a support-respecting label under the
manuscript's already compiled per-item H/K margin. -/
theorem SpernerRationalLabelQuery.support {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (V rho gamma eps delta lam M₀ : ℚ)
    (hV : 0 ≤ V)
    (hitem : ∀ a g, |v a g| ≤ V)
    (hrho : 0 ≤ rho) (hgamma : 0 ≤ gamma)
    (hrhoUpper : (n : ℚ) * rho < 1)
    (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (wq : Fin n → ℚ) (wr : stdSimplex ℝ (Fin n))
    (hw : ∀ i, (wq i : ℝ) = wr.1 i)
    (Q : SpernerRationalLabelQuery v rho eps lam M₀ wq)
    (hM₀ : 0 ≤ M₀)
    (hmargin :
      ((n - 1 : ℕ) : ℝ) *
          ((eps : ℝ) * pricePrefixBound n m (M₀ : ℝ) +
            (rho : ℝ) *
              (2 * (((m / n : ℕ) : ℝ) + 1) * (V : ℝ))) +
          4 * (delta : ℝ) <
        (gamma : ℝ) * (1 / (n : ℝ) - (rho : ℝ)) -
          (rho : ℝ) *
            (2 * (((m / n : ℕ) : ℝ) + 2) * (V : ℝ))) :
    wr.1 (Q.label hn hmn gamma delta) ≠ 0 := by
  have hweight :
      (fun i => (spernerRationalWeight n rho wq i : ℝ)) =
        simplexWeights (rho : ℝ) wr := by
    funext i
    exact spernerRationalWeight_cast rho wq wr hw i
  have hscore : IsScoreMax (fun a g => (v a g : ℝ))
      (simplexWeights (rho : ℝ) wr)
      (fun g => (Q.dual.price g : ℝ)) (eps : ℝ)
      Q.allocation.1 := by
    simpa only [hweight] using Q.scoreMax heps
  have hprice (g : Fin m) :
      |(Q.dual.price g : ℝ)| ≤ (M₀ : ℝ) := by
    exact_mod_cast Q.price_bound g
  have hrealV : (0 : ℝ) ≤ V := by exact_mod_cast hV
  have hrealItem : ∀ a g, |(v a g : ℝ)| ≤ (V : ℝ) := by
    intro a g
    exact_mod_cast hitem a g
  have hrealRho : (0 : ℝ) ≤ rho := by exact_mod_cast hrho
  have hrealGamma : (0 : ℝ) ≤ gamma := by exact_mod_cast hgamma
  have hrealUpper : (n : ℝ) * (rho : ℝ) < 1 := by
    exact_mod_cast hrhoUpper
  have hrealEps : (0 : ℝ) ≤ eps := by exact_mod_cast heps
  have hrealDelta : (0 : ℝ) ≤ delta := by exact_mod_cast hdelta
  have hrealM : (0 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hmin := spernerRationalShiftedLabel_real_min
    hn hmn v rho gamma delta wq wr hw Q.allocation
  exact minimum_shifted_divergence_has_support_item
    hn hmn (fun a g => (v a g : ℝ))
    (V : ℝ) (rho : ℝ) (gamma : ℝ) (eps : ℝ) (delta : ℝ)
    hrealV hrealItem hrealRho hrealGamma hrealUpper
    hrealEps hrealDelta Q.allocation wr
    (fun g => (Q.dual.price g : ℝ)) (M₀ : ℝ) hrealM
    hprice hscore hmargin (Q.label hn hmn gamma delta)
    (fun k => hmin k)


/-- A rational QP optimum supplies a mathematical exact label query: the
signed-slot component has a finite optimum. This is an existence result,
with no algorithmic running-time conclusion. -/
theorem exists_spernerRationalLabelQuery_of_qpOpt {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (w : Fin n → ℚ)
    (hqp : ∃ y : SpernerRationalQPPoint n m,
      IsSpernerRationalQPOptimum v
        (spernerRationalWeight n rho w) M₀ lam y) :
    Nonempty (SpernerRationalLabelQuery v rho eps lam M₀ w) := by
  obtain ⟨y, hy⟩ := hqp
  obtain ⟨S, hS, hmax⟩ := exists_spernerSignedSlot_scoreMax
    hn v (spernerRationalWeight n rho w) y.price eps
  exact ⟨⟨y, hy, S, hS, hmax⟩⟩

end FairDivision.FE
