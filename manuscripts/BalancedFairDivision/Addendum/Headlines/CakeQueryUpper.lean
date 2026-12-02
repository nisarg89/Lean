import BalancedFairDivision.Addendum.CakeProtocolMapOutput
import BalancedFairDivision.Addendum.CakeQueryUpperBudget
import BalancedFairDivision.Addendum.CakeRWUpperDivision
import BalancedFairDivision.Addendum.CakeRWUpperOutput
import BalancedFairDivision.Addendum.CakeRWUpperValue

/-! Step-bounded form of `thm:cake-query-upper`. The query-counted form is in
`CakeQueryUpperQueries`. The formal protocol evaluates both grid endpoints in
addition to the interior points queried in the manuscript. -/

set_option autoImplicit false

namespace FairDivision.BF.Headlines

open MeasureTheory
open FairDivision.BF.Addendum.CakeQueryLowerHeadline
open FairDivision.BF.Addendum.CakeQueryModel
open FairDivision.BF.Addendum.CakeRWUpperDivision
open FairDivision.BF.Addendum.CakeRWUpperValue
open BalancedFairDivision.Addendum.CakeQueryUpperBudget
open BalancedFairDivision.Addendum.CakeRWUpperOutput

/-- There is an absolute constant `C` and, for every `n ≥ 1` and `ε > 0`, a
deterministic Robertson–Webb protocol that, on every identical nonatomic
valuation `w` and every valid oracle for it, halts with a complete,
2-connected, `ε`-balanced, envy-free division of the cake, after at most
`C · (n + 1/ε)` protocol steps. The division is an `n`-agent `Division`, and the
profile is `fun _ => w`. -/
theorem cake_query_upper :
    ∃ C : ℝ, ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
      ∃ protocol : Protocol (Fin n) (Division n),
        ∀ (w : Valuation) (oracle : Oracle (Fin n)), oracle.Valid (fun _ => w) →
          ∃ steps output, protocol.HaltsAt oracle steps output ∧
            (steps : ℝ) ≤ C * ((n : ℝ) + 1 / ε) ∧
            IsComplete output ∧
            (∀ i, IsTwoIntervalUnion (output i)) ∧
            IsBalanced ε output ∧
            IsEnvyFree (fun _ => w) output := by
  refine ⟨8, ?_⟩
  intro n ε hn hε
  obtain ⟨protocol, hprotocol⟩ := full_uniform_labeled_protocol (n := n) hn hε
  let convert : LabeledOutput n → Division n := fun out => division out.label out.cuts
  refine ⟨Protocol.mapOutput protocol convert, ?_⟩
  intro w oracle hvalid
  obtain ⟨steps, out, hsteps, hhalts, hmono, hstart, hfinish, ⟨_, hcommon⟩, _, hpair⟩ :=
    hprotocol w hvalid
  refine ⟨steps, convert out, Protocol.HaltsAt.mapOutput hhalts convert,
    steps_le_real_budget hn hε hsteps, division_isComplete out.label hmono hstart hfinish,
    fun i => division_isTwoIntervalUnion out.label hmono i (hcommon i).1, ?_, ?_⟩
  · intro i j
    change volume.real (division out.label out.cuts i) -
      volume.real (division out.label out.cuts j) ≤ ε
    rw [volumeReal_division out.label hmono i, volumeReal_division out.label hmono j]
    exact (le_abs_self _).trans (hpair i j)
  · exact isEnvyFree_of_common_shareValue out.label out.cuts hmono w
      (fun _ => rfl) (fun _ => rfl) (fun i => (hcommon i).2)

end FairDivision.BF.Headlines
