import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionNonempty
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerGoodCopiesTwoSigns

/-!
# Fixed-size StrongSperner answer from the Pure-Circuit selection stage

The purification count, robust sorting facts, and selected feedback
conditions imply an answer of exactly `2N` original good circuit copies.
This packages the paper's Selection and Solution lemmas at the answer
shape needed by a Boolean search reduction. The actual circuit gate-array
and word-level polynomial decoder remain separate proofs.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every satisfying assignment that supplies the Selection Lemma's
explicit stage facts yields a fixed-size StrongSperner answer. -/
theorem paperSelection_fixedStrongSpernerAnswer
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (S : StrongSpernerLabel N M)
    (roots : Fin N → Fin M → PureValue)
    (copies : Fin (3 * N * M * M) → Fin N → Fin M → PureValue)
    (values sorted : Fin N → Fin (3 * N * M * M) → PureValue)
    (good : Finset (Fin (3 * N * M * M)))
    (hgoodCard : 3 * N * M * M - N * M ≤ good.card)
    (hroot : ∀ i j,
      roots i j = sorted i (paperSelectedRank N M hN hM j))
    (hcopy : ∀ k ∈ good, ∀ i j,
      (roots i j).IsPure → copies k i j = roots i j)
    (hlabel : ∀ k ∈ good, ∀ i,
      values i k = if S.label (unaryPoint hM copies k) i
        then .one else .zero)
    (hprefix : ∀ i k,
      k.val < (Finset.univ.filter
        (fun q : Fin (3 * N * M * M) => values i q = .zero)).card →
        sorted i k = .zero)
    (hsuffix : ∀ i k,
      3 * N * M * M -
        (Finset.univ.filter
          (fun q : Fin (3 * N * M * M) => values i q = .one)).card ≤
        k.val → sorted i k = .one) :
    S.IsSolution (fun j =>
      (unaryPoint hM copies)
        (S.goodCopyTwoSignIndex
          (unaryPoint hM copies) good
          (paperSelection_goodCopiesSolve_of_card N M hN hM S
            roots copies values sorted good hgoodCard
            hroot hcopy hlabel hprefix hsuffix) j)) := by
  let hgood := paperSelection_goodCopiesSolve_of_card
    N M hN hM S roots copies values sorted good hgoodCard
      hroot hcopy hlabel hprefix hsuffix
  exact S.goodCopyTwoSignSolution
    (unaryPoint hM copies) good hgood

end FairDivision.FE.Hardness
