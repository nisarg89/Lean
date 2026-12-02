import BalancedFairDivision.Addendum.CakeQueryModel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Query budget for the uniform cake protocol

`queryStep` and `queryCount` count the queries issued during a Robertson–Webb run.

The numeric bound takes the fuel estimate exported by
`CakeRWUniformFull.full_uniform_protocol` as a hypothesis so it also applies to variants
that return a different output type with the same fuel bound.
-/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.CakeQueryUpperBudget

open FairDivision.BF.Addendum.CakeQueryModel

/-- A step contributes one query exactly when the protocol issues a query. -/
def queryStep {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) (k : ℕ) : ℕ :=
  match protocol.run oracle k with
  | .inl history =>
    match protocol history with
    | .inl _ => 1
    | .inr _ => 0
  | .inr _ => 0

/-- The number of queries issued in the first `steps` protocol steps. -/
def queryCount {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) : ℕ → ℕ
  | 0 => 0
  | k + 1 => queryCount protocol oracle k + queryStep protocol oracle k

private theorem queryStep_le_one {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) (k : ℕ) : queryStep protocol oracle k ≤ 1 := by
  cases hrun : protocol.run oracle k with
  | inl history => cases hmove : protocol history <;> simp [queryStep, hrun, hmove]
  | inr output => simp [queryStep, hrun]

theorem queryCount_le_steps {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) (steps : ℕ) : queryCount protocol oracle steps ≤ steps := by
  induction steps with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change queryCount protocol oracle k + queryStep protocol oracle k ≤ k + 1
    exact Nat.add_le_add ih (queryStep_le_one protocol oracle k)

/-- The uniform protocol's fuel bound is at most `8 * (n + 1 / ε)`. -/
theorem steps_le_real_budget {n steps : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hsteps : steps ≤ ⌈8 / ε⌉₊ + 2 * n + 1) :
    (steps : ℝ) ≤ 8 * ((n : ℝ) + 1 / ε) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsteps' : (steps : ℝ) ≤ (⌈8 / ε⌉₊ : ℝ) + 2 * (n : ℝ) + 1 := by
    exact_mod_cast hsteps
  have hceil : (⌈8 / ε⌉₊ : ℝ) < 8 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  simp only [div_eq_mul_inv, one_mul] at hsteps' hceil ⊢
  linarith only [hn', hsteps', hceil]

theorem queryCount_le_real_budget {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) {n steps : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hsteps : steps ≤ ⌈8 / ε⌉₊ + 2 * n + 1) :
    (queryCount protocol oracle steps : ℝ) ≤ 8 * ((n : ℝ) + 1 / ε) := by
  have hcount : (queryCount protocol oracle steps : ℝ) ≤ (steps : ℝ) := by
    exact_mod_cast queryCount_le_steps protocol oracle steps
  exact hcount.trans (steps_le_real_budget hn hε hsteps)


end BalancedFairDivision.Addendum.CakeQueryUpperBudget
