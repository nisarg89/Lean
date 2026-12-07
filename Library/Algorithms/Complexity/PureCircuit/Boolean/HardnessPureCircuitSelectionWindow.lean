import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPurificationCopies

/-!
# The short impure window in DFHM's selection stage

The Sorting Lemma places every impure output between a zero prefix and a
one suffix. The Selection Lemma samples positions farther apart than this
middle window is long. This module proves the resulting one-exception bound
without assuming a particular sorting-network implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The paper samples ranks `S, 2S, …, MS`; indices here start at zero. -/
def sampledRank (M K S : ℕ) (hS : 0 < S) (hfit : M * S ≤ K)
    (j : Fin M) : Fin K :=
  ⟨(j.val + 1) * S - 1, by
    have hj : j.val + 1 ≤ M := by omega
    have hmul : (j.val + 1) * S ≤ M * S :=
      Nat.mul_le_mul_right S hj
    have hpos : 0 < (j.val + 1) * S :=
      Nat.mul_pos (by omega) hS
    omega⟩

/-- Consecutive sampled ranks are separated by at least `S`. -/
theorem sampledRank_sep (M K S : ℕ) (hS : 0 < S)
    (hfit : M * S ≤ K) (a b : Fin M) (hab : a.val < b.val) :
    (sampledRank M K S hS hfit a).val + S ≤
      (sampledRank M K S hS hfit b).val := by
  have hmul : (a.val + 2) * S ≤ (b.val + 1) * S :=
    Nat.mul_le_mul_right S (by omega)
  have hstep : (a.val + 2) * S = (a.val + 1) * S + S := by ring
  have ha : 0 < (a.val + 1) * S := Nat.mul_pos (by omega) hS
  have hb : 0 < (b.val + 1) * S := Nat.mul_pos (by omega) hS
  change (a.val + 1) * S - 1 + S ≤ (b.val + 1) * S - 1
  omega

/-- The selected ranks fit inside the available `3NM²` copies. -/
theorem sampledRank_fit_NM (N M : ℕ) :
    M * (2 * N * M) ≤ 3 * N * M * M := by
  nlinarith [Nat.zero_le (N * M * M)]

/-- The Sorting Lemma's pure prefix and suffix surround an interval of
length at most `B` whenever at least `K-B` input values are pure. -/
theorem shortImpureWindow_of_manyPure {K B : ℕ}
    (values sorted : Fin K → PureValue) (good : Finset (Fin K))
    (hgood : K - B ≤ good.card)
    (hpure : ∀ k ∈ good, (values k).IsPure)
    (hprefix : ∀ k : Fin K,
      k.val < (Finset.univ.filter
        (fun q : Fin K => values q = .zero)).card →
        sorted k = .zero)
    (hsuffix : ∀ k : Fin K,
      K - (Finset.univ.filter
        (fun q : Fin K => values q = .one)).card ≤ k.val →
        sorted k = .one) :
    ∃ lo hi : ℕ,
      hi ≤ lo + B ∧
      (∀ k : Fin K, k.val < lo → sorted k = .zero) ∧
      (∀ k : Fin K, hi ≤ k.val → sorted k = .one) := by
  classical
  let zeros : Finset (Fin K) :=
    Finset.univ.filter (fun q => values q = .zero)
  let ones : Finset (Fin K) :=
    Finset.univ.filter (fun q => values q = .one)
  have hsubset : good ⊆ zeros ∪ ones := by
    intro k hk
    rcases hpure k hk with hz | ho
    · exact Finset.mem_union.mpr (Or.inl (by simp [zeros, hz]))
    · exact Finset.mem_union.mpr (Or.inr (by simp [ones, ho]))
  have hcount : K - B ≤ zeros.card + ones.card := by
    calc
      K - B ≤ good.card := hgood
      _ ≤ (zeros ∪ ones).card := Finset.card_le_card hsubset
      _ ≤ zeros.card + ones.card := Finset.card_union_le zeros ones
  have hwidth : K - ones.card ≤ zeros.card + B := by omega
  refine ⟨zeros.card, K - ones.card, hwidth, ?_, ?_⟩
  · simpa [zeros] using hprefix
  · simpa [ones] using hsuffix

/-- At most one selected position can lie in an interval shorter than the
minimum gap between distinct selected positions. -/
theorem selected_window_card_le_one {M K B S : ℕ}
    (selected : Fin M → Fin K)
    (hsep : ∀ a b : Fin M, a.val < b.val →
      (selected a).val + S ≤ (selected b).val)
    (hgap : B < S) (lo hi : ℕ) (hwidth : hi ≤ lo + B) :
    (Finset.univ.filter (fun j : Fin M =>
      lo ≤ (selected j).val ∧ (selected j).val < hi)).card ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hne
  have horder : a.val < b.val ∨ b.val < a.val := by
    have hval : a.val ≠ b.val := by
      intro heq
      exact hne (Fin.ext heq)
    omega
  rcases horder with hab | hba
  · have hfar := hsep a b hab
    omega
  · have hfar := hsep b a hba
    omega

/-- If a sorted output has a zero prefix and a one suffix, all impure
selected values lie in the short middle window. -/
theorem selected_impure_card_le_one {M K B S : ℕ}
    (selected : Fin M → Fin K) (output : Fin K → PureValue)
    (hsep : ∀ a b : Fin M, a.val < b.val →
      (selected a).val + S ≤ (selected b).val)
    (hgap : B < S) (lo hi : ℕ) (hwidth : hi ≤ lo + B)
    (hzero : ∀ k : Fin K, k.val < lo → output k = .zero)
    (hone : ∀ k : Fin K, hi ≤ k.val → output k = .one) :
    (Finset.univ.filter (fun j : Fin M =>
      ¬ (output (selected j)).IsPure)).card ≤ 1 := by
  classical
  have hsubset :
      (Finset.univ.filter (fun j : Fin M =>
        ¬ (output (selected j)).IsPure)) ⊆
      (Finset.univ.filter (fun j : Fin M =>
        lo ≤ (selected j).val ∧ (selected j).val < hi)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    constructor
    · by_contra hlt
      have hpure := hzero (selected j) (by omega)
      exact hj (Or.inl hpure)
    · by_contra hge
      have hpure := hone (selected j) (by omega)
      exact hj (Or.inr hpure)
  exact (Finset.card_le_card hsubset).trans
    (selected_window_card_le_one selected hsep hgap lo hi hwidth)

/-- If at least `K-B` inputs are pure, the Sorting Lemma's zero prefix
and one suffix leave a middle window of length at most `B`. -/
theorem selected_impure_card_le_one_of_counts {M K B S : ℕ}
    (selected : Fin M → Fin K) (output : Fin K → PureValue)
    (hsep : ∀ a b : Fin M, a.val < b.val →
      (selected a).val + S ≤ (selected b).val)
    (hgap : B < S) (K₀ K₁ : ℕ)
    (hcounts : K - B ≤ K₀ + K₁)
    (hzero : ∀ k : Fin K, k.val < K₀ → output k = .zero)
    (hone : ∀ k : Fin K, K - K₁ ≤ k.val → output k = .one) :
    (Finset.univ.filter (fun j : Fin M =>
      ¬ (output (selected j)).IsPure)).card ≤ 1 := by
  have hwidth : K - K₁ ≤ K₀ + B := by omega
  exact selected_impure_card_le_one selected output hsep hgap
    K₀ (K - K₁) hwidth hzero hone

/-- The cardinality conclusion can be used as the manuscript's
"at most one impure original input" statement. -/
theorem selected_pure_except_one {M K : ℕ} (hM : 0 < M)
    (selected : Fin M → Fin K) (output : Fin K → PureValue)
    (hbad : (Finset.univ.filter (fun j : Fin M =>
      ¬ (output (selected j)).IsPure)).card ≤ 1) :
    ∃ exception : Fin M, ∀ j : Fin M, j ≠ exception →
      (output (selected j)).IsPure := by
  classical
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨exception, hsubset⟩ :=
    Finset.card_le_one_iff_subset_singleton.mp hbad
  refine ⟨exception, ?_⟩
  intro j hne
  by_contra hnot
  have hj : j ∈ Finset.univ.filter (fun i : Fin M =>
      ¬ (output (selected i)).IsPure) := by
    simp [hnot]
  exact hne (Finset.mem_singleton.mp (hsubset hj))

/-- DFHM's zero-based sample at one-based rank `(j+1)·2NM`. -/
def paperSelectedRank (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (j : Fin M) : Fin (3 * N * M * M) :=
  sampledRank M (3 * N * M * M) (2 * N * M)
    (by have hNM : 0 < N * M := Nat.mul_pos hN (by omega)
        nlinarith)
    (sampledRank_fit_NM N M) j

/-- Every sampled rank is in the long zero prefix when at least
`K-NM` inputs are zero. -/
theorem paperSelectedRank_lt_zeroPrefix (N M : ℕ) (hN : 0 < N)
    (hM : 2 ≤ M) (j : Fin M) :
    (paperSelectedRank N M hN hM j).val <
      3 * N * M * M - N * M := by
  have hj : j.val + 1 ≤ M := by omega
  have hmul : (j.val + 1) * (2 * N * M) ≤ M * (2 * N * M) :=
    Nat.mul_le_mul_right (2 * N * M) hj
  have hNM : 0 < N * M := Nat.mul_pos hN (by omega)
  have hS : 0 < 2 * N * M := by nlinarith
  have hpos : 0 < (j.val + 1) * (2 * N * M) :=
    Nat.mul_pos (by omega) hS
  have hMmul : N * M ≤ N * M * M := by
    calc
      N * M = (N * M) * 1 := by ring
      _ ≤ (N * M) * M := Nat.mul_le_mul_left (N * M) (by omega)
      _ = N * M * M := by ring
  have hmain : M * (2 * N * M) + N * M ≤ 3 * N * M * M := by
    nlinarith
  change (j.val + 1) * (2 * N * M) - 1 <
    3 * N * M * M - N * M
  omega

/-- Every sampled rank is in the long one suffix when at least
`K-NM` inputs are one. -/
theorem paperSelectedRank_ge_oneSuffix (N M : ℕ) (hN : 0 < N)
    (hM : 2 ≤ M) (j : Fin M) :
    N * M ≤ (paperSelectedRank N M hN hM j).val := by
  have hNM : 0 < N * M := Nat.mul_pos hN (by omega)
  have hj : 0 < j.val + 1 := by omega
  have hmul : 1 * (2 * N * M) ≤ (j.val + 1) * (2 * N * M) :=
    Nat.mul_le_mul_right (2 * N * M) (by omega)
  have hdouble : 2 * N * M = N * M + N * M := by ring
  change N * M ≤ (j.val + 1) * (2 * N * M) - 1
  omega

/-- DFHM's choice `K = 3NM²` and sample spacing `2NM` leaves at
most one selected coordinate impure, once its Sorting Lemma has established
a middle window of length at most `NM`. -/
theorem paperSelectedRank_impure_card_le_one (N M : ℕ) (hN : 0 < N)
    (hM : 2 ≤ M)
    (output : Fin (3 * N * M * M) → PureValue)
    (lo hi : ℕ) (hwidth : hi ≤ lo + N * M)
    (hzero : ∀ k : Fin (3 * N * M * M),
      k.val < lo → output k = .zero)
    (hone : ∀ k : Fin (3 * N * M * M),
      hi ≤ k.val → output k = .one) :
    (Finset.univ.filter (fun j : Fin M =>
      ¬ (output (paperSelectedRank N M hN hM j)).IsPure)).card ≤ 1 := by
  have hNM : 0 < N * M := Nat.mul_pos hN (by omega)
  have hS : 0 < 2 * N * M := by nlinarith
  have hgap : N * M < 2 * N * M := by nlinarith
  change
    (Finset.univ.filter (fun j : Fin M =>
      ¬ (output (sampledRank M (3 * N * M * M)
        (2 * N * M) hS (sampledRank_fit_NM N M) j)).IsPure)).card ≤ 1
  exact selected_impure_card_le_one
    (sampledRank M (3 * N * M * M) (2 * N * M) hS
      (sampledRank_fit_NM N M))
    output (sampledRank_sep M (3 * N * M * M) (2 * N * M)
      hS (sampledRank_fit_NM N M))
    hgap lo hi hwidth hzero hone

end FairDivision.FE.Hardness
