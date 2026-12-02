import FairDivision.Cake.Model

/-! The paper’s numerical upper-bound statement. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake

open FairDivision.Cake

open FairDivision.Cake
open scoped ENNReal

def LinearUpper (kind : Kind) : Prop :=
  ∃ queries intervals : ℕ, 0 < queries ∧ 0 < intervals ∧
    ∀ n : ℕ, 0 < n → ∃ p : Protocol n,
      p.Solves kind (fun _ D => D.1 ≤ intervals * n) ∧
      ∀ profile policy, policy.Legal profile →
        p.expectedQueries profile policy ≤ ((queries * n : ℕ) : ℝ≥0∞)

end RandomizedProportionalCake
