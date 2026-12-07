import FairDivision.Computation.Optimization.Convexity.FiniteTheoremAlternative
import FairDivision.Markets.Matching.DivisibleSupportedFace

/-!
# Finite dual system at a divisible Pareto allocation

For a fixed feasible allocation `x`, the variables are positive welfare
weights, row potentials, and item prices.  Both directions of a tight-edge
inequality are imposed only on the positive support of `x`.  A Farkas
certificate for infeasibility will encode a Pareto-improving tangent flow.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Welfare weights, row potentials, and item prices. -/
abbrev DivisibleDualVariable (n m : ℕ) : Type :=
  Fin n ⊕ (Fin n ⊕ Fin m)

/-- Positive-weight rows, upper dual rows, and tight-edge reverse rows. -/
abbrev DivisibleDualRow (n m : ℕ) : Type :=
  Fin n ⊕ ((Fin n × Fin m) ⊕ (Fin n × Fin m))

/-- One coefficient of `ξ_i + p_g - α_i v_ig`. -/
def divisibleDualUpperCoeff {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (i : Fin n) (g : Fin m) : DivisibleDualVariable n m → ℝ
  | .inl k => if i = k then -v i g else 0
  | .inr (.inl k) => if i = k then 1 else 0
  | .inr (.inr h) => if g = h then 1 else 0

/-- The finite Farkas matrix for strict positive weights and an exact tight
dual at `x`. A reverse row is vacuous on zero allocation coordinates. -/
noncomputable def divisiblePositiveDualA {n m : ℕ} (v x : Fin n → Fin m → ℝ) :
    DivisibleDualRow n m → DivisibleDualVariable n m → ℝ
  | .inl i, .inl k => if i = k then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl (i, g)), col => divisibleDualUpperCoeff v i g col
  | .inr (.inr (i, g)), col =>
      if x i g = 0 then 0 else -divisibleDualUpperCoeff v i g col

/-- Right-hand side of the finite positive-dual system. -/
def divisiblePositiveDualB {n m : ℕ} : DivisibleDualRow n m → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- Decode the variable vector. -/
def divisibleDualWeight {n m : ℕ}
    (q : DivisibleDualVariable n m → ℝ) (i : Fin n) : ℝ := q (.inl i)

def divisibleDualPotential {n m : ℕ}
    (q : DivisibleDualVariable n m → ℝ) (i : Fin n) : ℝ := q (.inr (.inl i))

def divisibleDualPrice {n m : ℕ}
    (q : DivisibleDualVariable n m → ℝ) (g : Fin m) : ℝ := q (.inr (.inr g))

end FairDivision.FE

namespace FairDivision.FE

open FairDivision.Optimization

/-- The positive-weight row reads `α_i`. -/
theorem divisiblePositiveDualA_weight_row {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (q : DivisibleDualVariable n m → ℝ) (i : Fin n) :
    (∑ col : DivisibleDualVariable n m,
      divisiblePositiveDualA v x (.inl i) col * q col) =
      divisibleDualWeight q i := by
  classical
  simp [divisiblePositiveDualA, divisibleDualWeight, Fintype.sum_sum_type]

/-- An upper dual row reads the usual weak-duality slack. -/
theorem divisiblePositiveDualA_upper_row {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (q : DivisibleDualVariable n m → ℝ) (i : Fin n) (g : Fin m) :
    (∑ col : DivisibleDualVariable n m,
      divisiblePositiveDualA v x (.inr (.inl (i, g))) col * q col) =
      divisibleDualPotential q i + divisibleDualPrice q g -
        divisibleDualWeight q i * v i g := by
  classical
  simp [divisiblePositiveDualA, divisibleDualUpperCoeff,
    divisibleDualWeight, divisibleDualPotential, divisibleDualPrice,
    Fintype.sum_sum_type]
  ring

/-- A reverse row reads minus the slack on a positive support edge. -/
theorem divisiblePositiveDualA_reverse_row {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (q : DivisibleDualVariable n m → ℝ) (i : Fin n) (g : Fin m)
    (hx : x i g ≠ 0) :
    (∑ col : DivisibleDualVariable n m,
      divisiblePositiveDualA v x (.inr (.inr (i, g))) col * q col) =
      divisibleDualWeight q i * v i g -
        divisibleDualPotential q i - divisibleDualPrice q g := by
  classical
  simp [divisiblePositiveDualA, divisibleDualUpperCoeff,
    divisibleDualWeight, divisibleDualPotential, divisibleDualPrice,
    Fintype.sum_sum_type, hx]
  ring

/-- Feasibility of the finite system supplies positive welfare weights and
an exact optimal dual certificate at every positive allocation coordinate. -/
theorem divisiblePositiveDual_of_feasible {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (hfeas : FiniteIsFeasible (divisiblePositiveDualA v x)
      (divisiblePositiveDualB (n := n) (m := m))) :
    ∃ α ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
      (∀ i, 0 < α i) ∧
      Optimization.DualFeasible v α ξ p ∧
      (∀ i g, x i g ≠ 0 → α i * v i g = ξ i + p g) := by
  obtain ⟨q, hq⟩ := hfeas
  let α := divisibleDualWeight q
  let ξ := divisibleDualPotential q
  let p := divisibleDualPrice q
  refine ⟨α, ξ, p, ?_, ?_, ?_⟩
  · intro i
    have hi := hq (.inl i)
    rw [divisiblePositiveDualA_weight_row] at hi
    change (1 : ℝ) ≤ α i at hi
    linarith
  · intro i g
    have hig := hq (.inr (.inl (i, g)))
    rw [divisiblePositiveDualA_upper_row] at hig
    change (0 : ℝ) ≤ ξ i + p g - α i * v i g at hig
    linarith
  · intro i g hx
    have hupper := hq (.inr (.inl (i, g)))
    have hlower := hq (.inr (.inr (i, g)))
    rw [divisiblePositiveDualA_upper_row] at hupper
    rw [divisiblePositiveDualA_reverse_row v x q i g hx] at hlower
    change (0 : ℝ) ≤ ξ i + p g - α i * v i g at hupper
    change (0 : ℝ) ≤ α i * v i g - ξ i - p g at hlower
    linarith

end FairDivision.FE
