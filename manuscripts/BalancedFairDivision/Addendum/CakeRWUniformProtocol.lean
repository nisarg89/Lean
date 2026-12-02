import BalancedFairDivision.Addendum.CakeRWUniformPlan
import BalancedFairDivision.Addendum.CakeQueryUpper
import BalancedFairDivision.Addendum.CakeGridInterpolation

/-!
# Uniform Robertson–Webb protocol for identical cake valuations

`CakeRWUniformPlan.exists_uniform_grid_plan` gives a function `Φ` from grid vectors to
labeled grid data, so that every valuation `w` with the same grid vector as `v` satisfies
the contract of `Φ (gridVec v)`. Here that datum is wired into the copy-plan protocol:
for every identical profile `fun _ => w`, the protocol built from `Φ (gridVec v)` halts
with the cuts, order, balance, and query bound of the headline, and the plan is the same
for every `w` with that grid vector.
-/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.CakeRWUniformProtocol

open FairDivision.BF.Addendum CakeQueryModel CakeGridQueryAssembly CakeGridInterpolation
open FairDivision.BF.Addendum.CakeQueryUpper
open BalancedFairDivision.Addendum.CakeGridPlanExistence
open BalancedFairDivision.Addendum.CakeRWUniformPlan
open scoped BigOperators

private theorem ordered_contract_of_grid {n slots cells : ℕ}
    (label : Fin slots → Fin n) (plan : GridPlan (Fin (slots + 1)) (Fin cells))
    (valuation : Valuation) (epsilon commonValue : ℝ)
    (candidate : LabeledGridContract label plan valuation epsilon commonValue) :
    OrderedPlannerContract label plan valuation epsilon (1 / (n : ℝ)) commonValue := by
  refine ⟨candidate.valid, candidate.width, candidate.start, candidate.finish,
    candidate.start_fixed, candidate.finish_fixed, candidate.internal_count, ?_, ?_, ?_⟩
  · intro agent
    simpa [owned, ownedSlots] using candidate.two agent
  · intro agent
    simpa [shareLength, owned, ownedSlots, leftCut, rightCut] using candidate.length_eq agent
  · intro agent
    simpa [owned, ownedSlots, leftCut, rightCut] using candidate.value_eq agent

/-- The uniform datum `Φ` is valid for every valuation with the same grid vector. -/
private theorem holds_of_same_grid {n : ℕ} {epsilon : ℝ}
    {Φ : (Fin (⌈8 / epsilon⌉₊ + 1) → ℝ) → GridData n ⌈8 / epsilon⌉₊}
    (hΦ : ∀ valuation : Valuation, (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).Holds epsilon valuation)
    {valuation w : Valuation} (hgrid : gridVec ⌈8 / epsilon⌉₊ w = gridVec ⌈8 / epsilon⌉₊ valuation) :
    (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).Holds epsilon w := by
  have := hΦ w
  rw [hgrid] at this
  exact this

/-- Uniform copy-plan protocol: one plan `Φ (gridVec v)` serves every identical valuation
`w` with the same grid vector, and the protocol built from it halts correctly for every
valid oracle answering for the identical profile `fun _ => w`. -/
theorem exists_uniform_cake_query_upper {n : ℕ} (positive : 0 < n) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ Φ : (Fin (⌈8 / epsilon⌉₊ + 1) → ℝ) → GridData n ⌈8 / epsilon⌉₊,
      ∀ (valuation w : Valuation), gridVec ⌈8 / epsilon⌉₊ w = gridVec ⌈8 / epsilon⌉₊ valuation →
        ∀ (reader : Fin n) {oracle : Oracle (Fin n)},
          oracle.Valid (fun _ : Fin n => w) →
          ∃ queries cuts,
            queries + (⌈8 / epsilon⌉₊ - 1) ≤ (⌈8 / epsilon⌉₊ - 1) + (2 * n - 1) ∧
            ((Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).plan.protocol reader).HaltsAt oracle
              (queries + 1) cuts ∧
            Monotone cuts ∧ (cuts 0 : ℝ) = 0 ∧ (cuts (Fin.last _) : ℝ) = 1 ∧
            (∀ agent, (owned (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).label agent).card ≤ 2 ∧
              shareValue (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).label cuts w agent =
                (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).commonValue) ∧
            (∀ agent, |shareLength (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).label cuts agent
                - 1 / (n : ℝ)| ≤ epsilon / 2) ∧
            ∀ first second,
              |shareLength (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).label cuts first
                - shareLength (Φ (gridVec ⌈8 / epsilon⌉₊ valuation)).label cuts second|
                ≤ epsilon := by
  obtain ⟨Φ, hΦ⟩ := exists_uniform_grid_plan positive hepsilon
  refine ⟨Φ, fun valuation w hgrid reader oracle oracleValid => ?_⟩
  obtain ⟨hslots, _hgridPlan, candidate⟩ := holds_of_same_grid hΦ hgrid
  let D := Φ (gridVec ⌈8 / epsilon⌉₊ valuation)
  let ordered := ordered_contract_of_grid D.label D.plan w epsilon D.commonValue candidate
  obtain ⟨queries, cuts, hqueries, hhalts, hmono, hstart, hfinish, hvalues, hshare, hpair⟩ :=
    ordered_plan_protocol_correct D.label D.plan reader oracleValid (le_of_lt hepsilon) ordered
  have htotal := query_count_le ⌈8 / epsilon⌉₊ n D.slots hslots
  refine ⟨queries, cuts, ?_, hhalts, hmono, hstart, hfinish, hvalues, ?_, hpair⟩
  · calc
      queries + (⌈8 / epsilon⌉₊ - 1) ≤
          (Finset.Ioo (0 : ℕ) ⌈8 / epsilon⌉₊).card + (D.slots - 1) := by
        rw [interior_grid_count]
        omega
      _ ≤ (⌈8 / epsilon⌉₊ - 1) + (2 * n - 1) := htotal
  · simpa using hshare


end BalancedFairDivision.Addendum.CakeRWUniformProtocol
