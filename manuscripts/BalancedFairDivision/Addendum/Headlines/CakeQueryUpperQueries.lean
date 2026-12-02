import BalancedFairDivision.Addendum.Headlines.CakeQueryUpper

/-! Query-counted form of `thm:cake-query-upper`.

`Protocol.run` advances one step per protocol move, so a halting step count
`steps` is not a query count. A step is a query exactly when the protocol, at
the current history `h`, emits `Sum.inl query`; the step then appends one reply.
`queryCount` counts these steps before `steps`. The headline's `O(n + 1/ε)` bound
must constrain `queryCount`, not the raw step count. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines.CakeQueryUpperQueries

open FairDivision.BF.Addendum.CakeQueryLowerHeadline
open FairDivision.BF.Addendum.CakeQueryModel

export BalancedFairDivision.Addendum.CakeQueryUpperBudget (queryStep queryCount)

/-- The query-counted contract: there is an absolute constant `C` and, for every
`n ≥ 1` and `ε > 0`, a deterministic protocol such that on every identical
nonatomic valuation `w` and valid oracle, the run halts at some step with a
complete, 2-connected, `ε`-balanced, envy-free division, and the number of
queries asked before halting is at most `C · (n + 1/ε)`. -/
theorem cake_query_upper_queries :
    ∃ C : ℝ, ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
      ∃ protocol : Protocol (Fin n) (Division n),
        ∀ (w : Valuation) (oracle : Oracle (Fin n)), oracle.Valid (fun _ => w) →
          ∃ steps output, protocol.HaltsAt oracle steps output ∧
            (queryCount protocol oracle steps : ℝ) ≤ C * ((n : ℝ) + 1 / ε) ∧
            IsComplete output ∧
            (∀ i, IsTwoIntervalUnion (output i)) ∧
            IsBalanced ε output ∧
            IsEnvyFree (fun _ => w) output := by
  obtain ⟨C, hC⟩ := FairDivision.BF.Headlines.cake_query_upper
  refine ⟨C, fun n ε hn hε => ?_⟩
  obtain ⟨protocol, hprotocol⟩ := hC n ε hn hε
  refine ⟨protocol, fun w oracle hvalid => ?_⟩
  obtain ⟨steps, output, hhalt, hsteps, hcomplete, htwo, hbalanced, hef⟩ :=
    hprotocol w oracle hvalid
  have hcount : (queryCount protocol oracle steps : ℝ) ≤ (steps : ℝ) := by
    exact_mod_cast BalancedFairDivision.Addendum.CakeQueryUpperBudget.queryCount_le_steps
      protocol oracle steps
  exact ⟨steps, output, hhalt, hcount.trans hsteps, hcomplete, htwo, hbalanced, hef⟩

end FairDivision.BF.Headlines.CakeQueryUpperQueries
