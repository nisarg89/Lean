import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionCluster
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionFeedback
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerSolution

/-!
# Selection feedback and the StrongSperner boundary contradiction

This composes the two clauses of DFHM's Selection Lemma with its Solution
Lemma. Sorting correctness, circuit label evaluation, and actual finite
gate-list construction are explicit premises to be discharged later.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- If good circuit copies evaluate their StrongSperner labels, unanimous
labels force every good decoded point to the opposite boundary. -/
theorem paperSelection_boundaryFeedback
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (S : StrongSpernerLabel N M)
    (roots : Fin N → Fin M → PureValue)
    (copies : Fin (3 * N * M * M) → Fin N → Fin M → PureValue)
    (values sorted : Fin N → Fin (3 * N * M * M) → PureValue)
    (good : Finset (Fin (3 * N * M * M)))
    (hgood : 3 * N * M * M - N * M ≤ good.card)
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
    ∀ (i : Fin N) (b : Bool),
      (∀ k ∈ good, S.label (unaryPoint hM copies k) i = b) →
      ∀ k ∈ good,
        (unaryPoint hM copies k i).val = if b then M - 1 else 0 := by
  intro i b hall
  cases b with
  | false =>
      have hvalues : ∀ k ∈ good, values i k = .zero := by
        intro k hk
        simpa [hall k hk] using hlabel k hk i
      have hroots : ∀ j, roots i j = .zero :=
        paperSelection_unanimous_zero N M hN hM good hgood
          (values i) (sorted i) (roots i) (hroot i)
          hvalues (hprefix i)
      intro k hk
      have hcopyzero : ∀ j, copies k i j = .zero := by
        intro j
        rw [hcopy k hk i j (Or.inl (hroots j)), hroots j]
      simpa [unaryPoint] using unaryGridCoord_all_zero hM
        (copies k i) hcopyzero
  | true =>
      have hvalues : ∀ k ∈ good, values i k = .one := by
        intro k hk
        simpa [hall k hk] using hlabel k hk i
      have hroots : ∀ j, roots i j = .one :=
        paperSelection_unanimous_one N M hN hM good hgood
          (values i) (sorted i) (roots i) (hroot i)
          hvalues (hsuffix i)
      intro k hk
      have hcopyone : ∀ j, copies k i j = .one := by
        intro j
        rw [hcopy k hk i j (Or.inr (hroots j)), hroots j]
      simpa [unaryPoint] using unaryGridCoord_all_one hM
        (copies k i) hcopyone

/-- The paper's last combinatorial step: good copies produce the covering
unit cluster, provided the sorter and gate-list semantic premises hold. -/
theorem paperSelection_goodCopiesSolve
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
    (hprefix : ∀ i k,
      k.val < (Finset.univ.filter
        (fun q : Fin (3 * N * M * M) => values i q = .zero)).card →
        sorted i k = .zero)
    (hsuffix : ∀ i k,
      3 * N * M * M -
        (Finset.univ.filter
          (fun q : Fin (3 * N * M * M) => values i q = .one)).card ≤
        k.val → sorted i k = .one) :
    S.GoodCopiesSolve (unaryPoint hM copies) good := by
  have hwindow : ∀ i : Fin N, ∃ lo hi : ℕ,
      hi ≤ lo + N * M ∧
      (∀ k : Fin (3 * N * M * M),
        k.val < lo → sorted i k = .zero) ∧
      (∀ k : Fin (3 * N * M * M),
        hi ≤ k.val → sorted i k = .one) := by
    intro i
    have hpure : ∀ k ∈ good, (values i k).IsPure := by
      intro k hk
      rw [hlabel k hk i]
      cases h : S.label (unaryPoint hM copies k) i <;>
        simp [PureValue.IsPure, h]
    exact shortImpureWindow_of_manyPure (values i) (sorted i)
      good hgoodCard hpure (hprefix i) (hsuffix i)
  apply S.goodCopiesSolve_of_feedback
    (unaryPoint hM copies) good hgood
  · exact paperSelection_goodCopies_cluster N M hN hM
      roots copies sorted good hroot hwindow hcopy
  · exact paperSelection_boundaryFeedback N M hN hM S
      roots copies values sorted good hgoodCard hroot hcopy
      hlabel hprefix hsuffix

end FairDivision.FE.Hardness
