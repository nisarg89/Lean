import FairDivision.Computation.Optimization.Prices.RegularizedDual
import Mathlib.Tactic

/-!
# Instance-derived rational selected-price quadratic program

This is the literal rational program in the FE manuscript's PPAD-membership
proof. The extra coordinate `uᵢ` linearizes `(ξᵢ)₊`. The point and constraints
are defined from the valuation table and query weights, with no oracle
assumption hidden in the definition. The lemmas below check feasibility,
normalization of `u`, and the connection to the real boxed dual.

The existence and polynomial-time computation of an exact rational optimum,
and a KKT certificate with polynomial bit length, remain separate obligations.
The focused module and axiom audit compile with only standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Price, row-potential, and positive-part variables of the manuscript QP. -/
structure SpernerRationalQPPoint (n m : ℕ) where
  xi : Fin n → ℚ
  price : Fin m → ℚ
  positiveXi : Fin n → ℚ

/-- The literal rational constraints of `Computing the Selected Prices`. -/
def SpernerRationalQPFeasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M₀ : ℚ) (y : SpernerRationalQPPoint n m) : Prop :=
  (∀ i g, weight i * v i g ≤ y.xi i + y.price g) ∧
  (∀ i, |y.xi i| ≤ M₀) ∧
  (∀ g, |y.price g| ≤ M₀) ∧
  (∀ i, 0 ≤ y.positiveXi i ∧ y.positiveXi i ≤ M₀ ∧
    y.xi i ≤ y.positiveXi i)

/-- The manuscript objective: balanced dual plus a positive quadratic
penalty on prices and row potentials. -/
def spernerRationalQPObjective {n m : ℕ}
    (lam : ℚ) (y : SpernerRationalQPPoint n m) : ℚ :=
  (∑ g : Fin m, y.price g) +
    (∑ i : Fin n, (((m / n : ℕ) : ℚ) * y.xi i + y.positiveXi i)) +
      lam * ((∑ i : Fin n, (y.xi i)^2) +
        (∑ g : Fin m, (y.price g)^2))

/-- Exact rational global minimizer, without a computational claim. -/
def IsSpernerRationalQPOptimum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M₀ lam : ℚ) (y : SpernerRationalQPPoint n m) : Prop :=
  SpernerRationalQPFeasible v weight M₀ y ∧
    ∀ x, SpernerRationalQPFeasible v weight M₀ x →
      spernerRationalQPObjective lam y ≤
        spernerRationalQPObjective lam x

/-- A simple feasible midpoint, with `u=ξ`, is a rational point whenever
weighted singleton values are bounded. The positive-above-row inequality
is tight here; a separate point supplies strict slack for ellipsoid search. -/
def spernerQPInteriorPoint (n m : ℕ) (M₀ : ℚ) :
    SpernerRationalQPPoint n m :=
  ⟨(fun _ => M₀ / 2), (fun _ => M₀ / 2), (fun _ => M₀ / 2)⟩

/-- Nonemptiness of the exact rational QP feasible set at `M₀=4V+1`. -/
theorem spernerQPInteriorPoint_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (V : ℚ) (hV : 0 ≤ V)
    (hweighted : ∀ i g, |weight i * v i g| ≤ V) :
    SpernerRationalQPFeasible v weight (4 * V + 1)
      (spernerQPInteriorPoint n m (4 * V + 1)) := by
  have hM : 0 ≤ 4 * V + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i g
    have hv := (abs_le.mp (hweighted i g)).2
    change weight i * v i g ≤
      (4 * V + 1) / 2 + (4 * V + 1) / 2
    linarith
  · intro i
    change |(4 * V + 1) / 2| ≤ 4 * V + 1
    rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ (4 * V + 1) / 2)]
    linarith
  · intro g
    change |(4 * V + 1) / 2| ≤ 4 * V + 1
    rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ (4 * V + 1) / 2)]
    linarith
  · intro i
    change 0 ≤ (4 * V + 1) / 2 ∧
      (4 * V + 1) / 2 ≤ 4 * V + 1 ∧
      (4 * V + 1) / 2 ≤ (4 * V + 1) / 2
    refine ⟨?_, ?_, le_refl _⟩
    · exact div_nonneg hM (by norm_num)
    · linarith

/-- For fixed `ξ,p`, the smallest feasible `u` is exactly `(ξ)₊`. -/
def spernerQPPositivePart {n m : ℕ}
    (y : SpernerRationalQPPoint n m) : SpernerRationalQPPoint n m :=
  { y with positiveXi := fun i => max (y.xi i) 0 }

/-- Replacing `u` by `(ξ)₊` preserves all manuscript QP constraints. -/
theorem spernerQPPositivePart_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M₀ : ℚ) (hM₀ : 0 ≤ M₀)
    (y : SpernerRationalQPPoint n m)
    (hy : SpernerRationalQPFeasible v weight M₀ y) :
    SpernerRationalQPFeasible v weight M₀
      (spernerQPPositivePart y) := by
  rcases hy with ⟨hdual, hxi, hp, hu⟩
  refine ⟨hdual, hxi, hp, ?_⟩
  intro i
  have hxiUpper : y.xi i ≤ M₀ := (abs_le.mp (hxi i)).2
  refine ⟨le_max_right _ _, ?_, le_max_left _ _⟩
  exact max_le hxiUpper hM₀

/-- The manuscript's linearization never raises the QP objective. -/
theorem spernerQPPositivePart_objective_le {n m : ℕ}
    (lam : ℚ) (y : SpernerRationalQPPoint n m)
    (hu : ∀ i, 0 ≤ y.positiveXi i ∧
      y.xi i ≤ y.positiveXi i) :
    spernerRationalQPObjective lam (spernerQPPositivePart y) ≤
      spernerRationalQPObjective lam y := by
  have hpoint : ∀ i, max (y.xi i) 0 ≤ y.positiveXi i := by
    intro i
    exact max_le (hu i).2 (hu i).1
  unfold spernerRationalQPObjective spernerQPPositivePart
  have hsum' :
      (∑ i : Fin n, (((m / n : ℕ) : ℚ) * y.xi i +
        max (y.xi i) 0)) ≤
      (∑ i : Fin n, (((m / n : ℕ) : ℚ) * y.xi i +
        y.positiveXi i)) := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [add_comm] using
      (add_le_add_left (hpoint i) (((m / n : ℕ) : ℚ) * y.xi i))
  linarith

/-- A rational QP optimum has precisely `uᵢ=(ξᵢ)₊`, including zero. -/
theorem spernerRationalQPOptimum_positivePart {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M₀ lam : ℚ) (hM₀ : 0 ≤ M₀)
    (y : SpernerRationalQPPoint n m)
    (hy : IsSpernerRationalQPOptimum v weight M₀ lam y)
    (i : Fin n) : y.positiveXi i = max (y.xi i) 0 := by
  have hnormalized := spernerQPPositivePart_feasible
    v weight M₀ hM₀ y hy.1
  have hopt := hy.2 (spernerQPPositivePart y) hnormalized
  have hu (j : Fin n) : max (y.xi j) 0 ≤ y.positiveXi j :=
    max_le (hy.1.2.2.2 j).2.2 (hy.1.2.2.2 j).1
  have hsum :
      (∑ j : Fin n, y.positiveXi j) ≤
        ∑ j : Fin n, max (y.xi j) 0 := by
    unfold spernerRationalQPObjective spernerQPPositivePart at hopt
    simp only [Finset.sum_add_distrib] at hopt
    linarith
  have hnonneg (j : Fin n) :
      0 ≤ y.positiveXi j - max (y.xi j) 0 :=
    sub_nonneg.mpr (hu j)
  have hsingle :
      y.positiveXi i - max (y.xi i) 0 ≤
        ∑ j : Fin n, (y.positiveXi j - max (y.xi j) 0) :=
    Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hnonneg j)
      (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at hsingle
  linarith [hnonneg i]

/-- Once the linearized positive part is minimized, the rational QP
objective is exactly the real selected-dual objective after casting. -/
theorem spernerRationalQPObjective_cast {n m : ℕ}
    (lam : ℚ) (y : SpernerRationalQPPoint n m)
    (hu : ∀ i, y.positiveXi i = max (y.xi i) 0) :
    (spernerRationalQPObjective lam y : ℝ) =
      regularizedDualObjective (lam : ℝ)
        ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) := by
  simp [spernerRationalQPObjective, regularizedDualObjective,
    balancedDualObjective, dualQuadraticPenalty, hu, Rat.cast_max]

/-- Any feasible rational QP point is a feasible point of the real boxed
balanced dual after embedding the valuation and weights into reals. -/
theorem spernerRationalQPFeasible_realDual {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M₀ : ℚ) (y : SpernerRationalQPPoint n m)
    (hy : SpernerRationalQPFeasible v weight M₀ y) :
    ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) ∈
      dualFeasibleBox (fun i g => (v i g : ℝ))
        (fun i => (weight i : ℝ)) (M₀ : ℝ) := by
  rcases hy with ⟨hdual, hxi, hp, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change |(y.xi i : ℝ)| ≤ (M₀ : ℝ)
    exact_mod_cast hxi i
  · intro g
    change |(y.price g : ℝ)| ≤ (M₀ : ℝ)
    exact_mod_cast hp g
  · intro i g
    change (weight i : ℝ) * (v i g : ℝ) ≤
      (y.xi i : ℝ) + (y.price g : ℝ)
    exact_mod_cast hdual i g

end FairDivision.FE
