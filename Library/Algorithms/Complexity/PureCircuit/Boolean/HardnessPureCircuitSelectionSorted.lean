import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSortingNetwork
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionSolution

/-!
# The manuscript's fixed sorter in the Selection Lemma

The checked bitonic network discharges the abstract sorting premise of the
compiled selection argument. The remaining concrete circuit obligation is to
realize this fixed comparator list by robust NOT/NOR/PURIFY gates.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every actual robust run of the checked fixed network has the zero-prefix
and one-suffix properties used by the paper's Selection Lemma. -/
theorem ComparatorRun.paperBitonicSteps_pure_prefix_suffix {K : ℕ}
    {values sorted : Fin K → PureValue}
    (run : ComparatorRun (paperBitonicSteps K) values sorted) :
    (∀ j : Fin K,
      j.val < (Finset.univ.filter
        (fun q : Fin K => values q = .zero)).card →
      sorted j = .zero) ∧
    (∀ j : Fin K,
      K - (Finset.univ.filter
        (fun q : Fin K => values q = .one)).card ≤ j.val →
      sorted j = .one) :=
  run.actual_pure_prefix_suffix (paperBitonicSteps_monotone K values)

/-- The manuscript's good-copy conclusion with its fixed polynomial sorter,
conditional only on the concrete robust gate runs and circuit-label premises. -/
theorem paperSelection_goodCopiesSolve_fixedSorter
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (S : StrongSpernerLabel N M)
    (roots : Fin N → Fin M → PureValue)
    (copies : Fin (3 * N * M * M) → Fin N → Fin M → PureValue)
    (values sorted : Fin N → Fin (3 * N * M * M) → PureValue)
    (good : Finset (Fin (3 * N * M * M)))
    (hgoodCard : 3 * N * M * M - N * M ≤ good.card)
    (hgood : good.Nonempty)
    (hroot : ∀ i j,
      roots i j = sorted i (paperSelectedRank N M hN hM j))
    (hcopy : ∀ k ∈ good, ∀ i j,
      (roots i j).IsPure → copies k i j = roots i j)
    (hlabel : ∀ k ∈ good, ∀ i,
      values i k = if S.label (unaryPoint hM copies k) i
        then .one else .zero)
    (hrun : ∀ i, ComparatorRun (paperBitonicSteps (3 * N * M * M))
      (values i) (sorted i)) :
    S.GoodCopiesSolve (unaryPoint hM copies) good := by
  have hsorted (i : Fin N) := (hrun i).paperBitonicSteps_pure_prefix_suffix
  exact paperSelection_goodCopiesSolve N M hN hM S roots copies values sorted
    good hgoodCard hgood hroot hcopy hlabel
    (fun i => (hsorted i).1) (fun i => (hsorted i).2)

end FairDivision.FE.Hardness
