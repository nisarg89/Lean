import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionSolution

/-!
# A good copy exists at the manuscript copy count

The Selection Lemma chooses `K = 3 N M²` copies and loses at most `N M`
of them in the purification stage. At positive dimension and side at least
two, that lower bound is strictly positive. This removes the separate
nonemptiness premise from the paper's final boundary argument.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The number of copies exceeds the maximum number of bad copies. -/
theorem paperCopyCount_exceeds_badCount
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M) :
    N * M < 3 * N * M * M := by
  have hMpos : 0 < M := by omega
  have hNM : 0 < N * M := Nat.mul_pos hN hMpos
  have hmul : N * M ≤ (N * M) * M := by
    calc
      N * M = (N * M) * 1 := by simp
      _ ≤ (N * M) * M := Nat.mul_le_mul_left _ (by omega)
  have hstrict : N * M < 3 * ((N * M) * M) := by omega
  nlinarith

/-- The cardinality bound from the actual PURIFY trees already supplies
one good copy; no extra solution promise is necessary. -/
theorem paperGoodCopies_nonempty
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (good : Finset (Fin (3 * N * M * M)))
    (hgoodCard : 3 * N * M * M - N * M ≤ good.card) :
    good.Nonempty := by
  have hstrict := paperCopyCount_exceeds_badCount N M hN hM
  have hpositive : 0 < 3 * N * M * M - N * M :=
    Nat.sub_pos_of_lt hstrict
  exact Finset.card_pos.mp (lt_of_lt_of_le hpositive hgoodCard)

/-- The paper's Selection/Solution step with its good-copy
nonemptiness discharged from the actual numerical copy count. -/
theorem paperSelection_goodCopiesSolve_of_card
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
    S.GoodCopiesSolve (unaryPoint hM copies) good := by
  exact paperSelection_goodCopiesSolve N M hN hM S
    roots copies values sorted good hgoodCard
    (paperGoodCopies_nonempty N M hN hM good hgoodCard)
    hroot hcopy hlabel hprefix hsuffix

end FairDivision.FE.Hardness
