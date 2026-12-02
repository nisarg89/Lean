import BalancedFairDivision.Addendum.ThreeAgentRoundingClassification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset

/-! Interpret the Boolean classifier using finite owner sets and bundle cardinalities. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open ThreeAgentRoundingClassification

/-- A partial item permits a pair of positions or all three positions. -/
theorem exists_code_of_allowed (S : Finset (Fin 3)) (hS : 2 ≤ S.card) :
    ∃ code : Fin 4, ∀ s : Fin 3, allows code s = true ↔ s ∈ S := by
  have h : ∀ S : Finset (Fin 3), 2 ≤ S.card →
      ∃ code : Fin 4, ∀ s : Fin 3, allows code s = true ↔ s ∈ S := by decide
  exact h S hS

private theorem finRange_filter_length {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length =
      (Finset.univ.filter fun i => p i = true).card := by
  have hsets : ((List.finRange n).filter p).toFinset = Finset.univ.filter (fun i => p i = true) := by
    ext i
    simp
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p), hsets]

theorem degree_eq_card {l : ℕ} (support : Support l) (s : Fin 3) :
    degree support s = (Finset.univ.filter fun g => allows (support g) s = true).card :=
  finRange_filter_length _

private theorem finThree_foldl_add_eq_sum (f : Fin 3 → ℕ) :
    (List.finRange 3).foldl (fun count i => count + f i) 0 = ∑ i, f i := by
  rw [Fin.sum_univ_three]
  change 0 + f 0 + f 1 + f 2 = f 0 + f 1 + f 2
  simp only [zero_add]

theorem quotaSum_eq_sum {l : ℕ} (quota : Quotas l) :
    quotaSum quota = ∑ s, (quota s).val := finThree_foldl_add_eq_sum _

theorem admissible_iff {l : ℕ} (support : Support l) (quota : Quotas l) :
    admissible support quota = true ↔
      (1 ≤ l ∧ l ≤ 4 ∧ quotaSum quota ≤ l ∧ rho quota ≤ 2 ∧
        (∑ pos, degree support pos) ≤ l + 4) ∧
      (∀ pos, 0 < 3 * (quota pos).val + rho quota ∧
        3 * (quota pos).val + rho quota < 3 * degree support pos) := by
  simp [admissible, Bool.and_eq_true, List.all_eq_true, finThree_foldl_add_eq_sum]

theorem vertices_iff {l : ℕ} (support : Support l) (quota : Quotas l) (a : Assignment l) :
    a ∈ vertices support quota ↔
      (∀ i, allows (support i) (a i) = true) ∧
      (∀ s, (quota s).val ≤ (Finset.univ.filter fun i => a i = s).card ∧
        (Finset.univ.filter fun i => a i = s).card ≤
          (quota s).val + (if rho quota = 0 then 0 else 1)) := by
  simp [vertices, mem_words, List.all_eq_true, finRange_filter_length, Bool.and_eq_true]

theorem classifier_oneClose_iff {l : ℕ} (a b : Assignment l) :
    ThreeAgentRoundingClassification.oneClose a b = true ↔
      ∀ s, (Finset.univ.filter fun i => a i = s ∧ b i ≠ s).card ≤ 1 ∧
        (Finset.univ.filter fun i => b i = s ∧ a i ≠ s).card ≤ 1 := by
  simp [ThreeAgentRoundingClassification.oneClose, List.all_eq_true, finRange_filter_length,
    Bool.and_eq_true]

theorem exceptional_center {l : ℕ} (support : Support l) (quota : Quotas l)
    (h : exceptional support quota = true) :
    l = 4 ∧ rho quota = 0 ∧ ∃ s, degree support s = 4 := by
  have h' : (l = 4 ∧ rho quota = 0) ∧
      ((List.finRange l).all fun item => (support item).val != 3) = true ∧
      ((List.finRange 3).any fun center =>
        decide (degree support center = 4 ∧ (quota center).val = 2) &&
        (List.finRange 3).all fun pos =>
          pos == center || decide (degree support pos = 2 ∧ (quota pos).val = 1)) = true := by
    simpa only [exceptional, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  obtain ⟨s, _, hs⟩ := List.any_eq_true.mp h'.2.2
  have he : (degree support s = 4 ∧ (quota s).val = 2) ∧
      ((List.finRange 3).all fun pos =>
        pos == s || decide (degree support pos = 2 ∧ (quota pos).val = 1)) = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hs
  exact ⟨h'.1.1, h'.1.2, s, he.1.1⟩

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
