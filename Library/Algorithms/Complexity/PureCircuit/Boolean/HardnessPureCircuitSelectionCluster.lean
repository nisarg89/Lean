import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionWindow
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnary

/-!
# Selection-stage cluster from sorted outputs and PURIFY copies

This packages the first clause of DFHM's Selection Lemma. The Sorting Lemma
supplies a short impure interval for each output coordinate; the exact
spaced ranks make all but one original unary input pure; the Purification
Lemma then makes every good copy agree outside that one position.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The paper's selection spacing and unary decoding yield a unit cluster
of good copies, once the sorting and pure-copy gate premises hold. -/
theorem paperSelection_goodCopies_cluster
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (roots : Fin N → Fin M → PureValue)
    (copies : Fin (3 * N * M * M) → Fin N → Fin M → PureValue)
    (sorted : Fin N → Fin (3 * N * M * M) → PureValue)
    (good : Finset (Fin (3 * N * M * M)))
    (hroot : ∀ i j,
      roots i j = sorted i (paperSelectedRank N M hN hM j))
    (hwindow : ∀ i : Fin N, ∃ lo hi : ℕ,
      hi ≤ lo + N * M ∧
      (∀ k : Fin (3 * N * M * M),
        k.val < lo → sorted i k = .zero) ∧
      (∀ k : Fin (3 * N * M * M),
        hi ≤ k.val → sorted i k = .one))
    (hcopy : ∀ k ∈ good, ∀ i j,
      (roots i j).IsPure → copies k i j = roots i j) :
    ∀ a ∈ good, ∀ b ∈ good, ∀ i,
      (unaryPoint hM copies a i).val ≤
        (unaryPoint hM copies b i).val + 1 ∧
      (unaryPoint hM copies b i).val ≤
        (unaryPoint hM copies a i).val + 1 := by
  classical
  have hexception : ∀ i : Fin N,
      ∃ exception : Fin M,
        ∀ j : Fin M, j ≠ exception → (roots i j).IsPure := by
    intro i
    obtain ⟨lo, hi, hwidth, hzero, hone⟩ := hwindow i
    have hbad :=
      paperSelectedRank_impure_card_le_one N M hN hM
        (sorted i) lo hi hwidth hzero hone
    obtain ⟨exception, hpure⟩ :=
      selected_pure_except_one (by omega)
        (paperSelectedRank N M hN hM) (sorted i) hbad
    refine ⟨exception, ?_⟩
    intro j hne
    simpa [hroot i j] using hpure j hne
  choose exception hroots using hexception
  exact goodUnaryPoints_cluster hM roots copies good exception hroots hcopy

end FairDivision.FE.Hardness
