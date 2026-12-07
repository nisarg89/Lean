import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionFixedAnswer
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitSelectionFeedback

/-!
# Selection with feedback forced at pure sorted outputs

Two NOT gates can copy a pure sorted value exactly to a unary root. The
three-valued source semantics leave the root unrestricted when that
sorted value is garbage. The paper's selection proof uses feedback only
at pure selected ranks: all but one rank when proving clustering, and
all ranks under a unanimous boundary hypothesis. This module states
and proves that precise conditional form, ready for the concrete
feedback gates.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The cluster argument requires exact feedback only at selected
positions whose sorted values are pure. -/
theorem paperSelection_goodCopies_cluster_conditionalFeedback
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (roots : Fin N → Fin M → PureValue)
    (copies : Fin (3 * N * M * M) → Fin N → Fin M → PureValue)
    (sorted : Fin N → Fin (3 * N * M * M) → PureValue)
    (good : Finset (Fin (3 * N * M * M)))
    (hrootPure : ∀ i j,
      (sorted i (paperSelectedRank N M hN hM j)).IsPure →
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
    have hsorted := hpure j hne
    rw [hrootPure i j hsorted]
    exact hsorted
  choose exception hroots using hexception
  exact goodUnaryPoints_cluster hM roots copies good exception
    hroots hcopy

/-- Unanimous zero labels make every selected sorted output pure;
conditional feedback then gives zero on every original unary root. -/
theorem paperSelection_unanimous_zero_conditionalFeedback
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (good : Finset (Fin (3 * N * M * M)))
    (hgood : 3 * N * M * M - N * M ≤ good.card)
    (values sorted : Fin (3 * N * M * M) → PureValue)
    (roots : Fin M → PureValue)
    (hrootPure : ∀ j,
      (sorted (paperSelectedRank N M hN hM j)).IsPure →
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
  have hselected : sorted (paperSelectedRank N M hN hM j) = .zero :=
    hprefix _ (lt_of_lt_of_le
      (paperSelectedRank_lt_zeroPrefix N M hN hM j) hcount)
  rw [hrootPure j (Or.inl hselected), hselected]

/-- The analogous one-suffix argument makes every unary root one. -/
theorem paperSelection_unanimous_one_conditionalFeedback
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (good : Finset (Fin (3 * N * M * M)))
    (hgood : 3 * N * M * M - N * M ≤ good.card)
    (values sorted : Fin (3 * N * M * M) → PureValue)
    (roots : Fin M → PureValue)
    (hrootPure : ∀ j,
      (sorted (paperSelectedRank N M hN hM j)).IsPure →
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
  have hselected : sorted (paperSelectedRank N M hN hM j) = .one :=
    hsuffix _ (htail.trans
      (paperSelectedRank_ge_oneSuffix N M hN hM j))
  rw [hrootPure j (Or.inr hselected), hselected]

/-- The full Selection/Solution Lemma remains valid with only the
feedback property furnished by the two-NOT copy gates. -/
theorem paperSelection_goodCopiesSolve_conditionalFeedback
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (S : StrongSpernerLabel N M)
    (roots : Fin N → Fin M → PureValue)
    (copies : Fin (3 * N * M * M) → Fin N → Fin M → PureValue)
    (values sorted : Fin N → Fin (3 * N * M * M) → PureValue)
    (good : Finset (Fin (3 * N * M * M)))
    (hgoodCard : 3 * N * M * M - N * M ≤ good.card)
    (hrootPure : ∀ i j,
      (sorted i (paperSelectedRank N M hN hM j)).IsPure →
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
  have hgood : good.Nonempty :=
    paperGoodCopies_nonempty N M hN hM good hgoodCard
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
    exact shortImpureWindow_of_manyPure
      (values i) (sorted i) good hgoodCard hpure
      (hprefix i) (hsuffix i)
  apply S.goodCopiesSolve_of_feedback
    (unaryPoint hM copies) good hgood
  · exact paperSelection_goodCopies_cluster_conditionalFeedback
      N M hN hM roots copies sorted good hrootPure
      hwindow hcopy
  · intro i b hall k hk
    cases b with
    | false =>
        have hallZero : ∀ a ∈ good, values i a = .zero := by
          intro a ha
          simpa [hall a ha] using hlabel a ha i
        have hroots :=
          paperSelection_unanimous_zero_conditionalFeedback
            N M hN hM good hgoodCard
            (values i) (sorted i) (roots i)
            (hrootPure i) hallZero (hprefix i)
        have hcopyZero : ∀ j, copies k i j = .zero := by
          intro j
          rw [hcopy k hk i j (Or.inl (hroots j)), hroots j]
        simpa [unaryPoint] using unaryGridCoord_all_zero
          hM (copies k i) hcopyZero
    | true =>
        have hallOne : ∀ a ∈ good, values i a = .one := by
          intro a ha
          simpa [hall a ha] using hlabel a ha i
        have hroots :=
          paperSelection_unanimous_one_conditionalFeedback
            N M hN hM good hgoodCard
            (values i) (sorted i) (roots i)
            (hrootPure i) hallOne (hsuffix i)
        have hcopyOne : ∀ j, copies k i j = .one := by
          intro j
          rw [hcopy k hk i j (Or.inr (hroots j)), hroots j]
        simpa [unaryPoint] using unaryGridCoord_all_one
          hM (copies k i) hcopyOne

end FairDivision.FE.Hardness
