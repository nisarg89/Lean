import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionWindow

/-!
# Unanimous good-copy outputs feed back to all original unary inputs

This is the second clause of DFHM's Selection Lemma. It uses only the
Sorting Lemma's pure prefix/suffix, the good-copy lower bound, and the
paper's exact sampled-rank inequalities.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- If every good copy outputs zero, the zero prefix covers every sampled
rank and therefore every original unary input is zero. -/
theorem paperSelection_unanimous_zero
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (good : Finset (Fin (3 * N * M * M)))
    (hgood : 3 * N * M * M - N * M ≤ good.card)
    (values sorted : Fin (3 * N * M * M) → PureValue)
    (roots : Fin M → PureValue)
    (hroot : ∀ j,
      roots j = sorted (paperSelectedRank N M hN hM j))
    (hall : ∀ k ∈ good, values k = .zero)
    (hprefix : ∀ k : Fin (3 * N * M * M),
      k.val < (Finset.univ.filter
        (fun q : Fin (3 * N * M * M) => values q = .zero)).card →
        sorted k = .zero) :
    ∀ j, roots j = .zero := by
  classical
  have hsubset : good ⊆ Finset.univ.filter
      (fun q : Fin (3 * N * M * M) => values q = .zero) := by
    intro k hk
    simp [hall k hk]
  have hcount : 3 * N * M * M - N * M ≤
      (Finset.univ.filter
        (fun q : Fin (3 * N * M * M) => values q = .zero)).card :=
    hgood.trans (Finset.card_le_card hsubset)
  intro j
  rw [hroot j]
  apply hprefix
  exact lt_of_lt_of_le (paperSelectedRank_lt_zeroPrefix N M hN hM j)
    hcount

/-- If every good copy outputs one, the one suffix covers every sampled
rank and therefore every original unary input is one. -/
theorem paperSelection_unanimous_one
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (good : Finset (Fin (3 * N * M * M)))
    (hgood : 3 * N * M * M - N * M ≤ good.card)
    (values sorted : Fin (3 * N * M * M) → PureValue)
    (roots : Fin M → PureValue)
    (hroot : ∀ j,
      roots j = sorted (paperSelectedRank N M hN hM j))
    (hall : ∀ k ∈ good, values k = .one)
    (hsuffix : ∀ k : Fin (3 * N * M * M),
      3 * N * M * M -
        (Finset.univ.filter
          (fun q : Fin (3 * N * M * M) => values q = .one)).card ≤
        k.val → sorted k = .one) :
    ∀ j, roots j = .one := by
  classical
  have hsubset : good ⊆ Finset.univ.filter
      (fun q : Fin (3 * N * M * M) => values q = .one) := by
    intro k hk
    simp [hall k hk]
  have hcount : 3 * N * M * M - N * M ≤
      (Finset.univ.filter
        (fun q : Fin (3 * N * M * M) => values q = .one)).card :=
    hgood.trans (Finset.card_le_card hsubset)
  have htail : 3 * N * M * M -
      (Finset.univ.filter
        (fun q : Fin (3 * N * M * M) => values q = .one)).card ≤
      N * M := by omega
  intro j
  rw [hroot j]
  apply hsuffix
  exact htail.trans (paperSelectedRank_ge_oneSuffix N M hN hM j)

end FairDivision.FE.Hardness
