import BalancedFairDivision.Addendum.HeterogeneousCoverageLower
import FairDivision.Finite.ProjectedAllocation

/-! The one-hidden-item common-valuation lower bound for `n < m < 2 * n`. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CommonSparsePairs

open HeterogeneousCoverage (Query ValueProgram)
open scoped BigOperators

def baseline {n m : ℕ} : HeterogeneousCoverage.Valuation n m :=
  fun _ items => if items = ∅ then 0 else 1

def specialOracle {n m : ℕ} (special : Fin m) : HeterogeneousCoverage.Valuation n m :=
  fun _ items => if items = ∅ ∨ items = {special} then 0 else 1

theorem specialOracle_normalizedMonotone {n m : ℕ} (special : Fin m) :
    HeterogeneousCoverage.NormalizedMonotone (specialOracle (n := n) special) := by
  intro agent
  refine ⟨by simp [specialOracle], ?_⟩
  intro small large subset
  have zeroDown : large = ∅ ∨ large = {special} → small = ∅ ∨ small = {special} := by
    rintro (rfl | rfl)
    · exact Or.inl (Finset.subset_empty.mp subset)
    · simpa only [Finset.subset_singleton_iff] using subset
  by_cases largeZero : large = ∅ ∨ large = {special}
  · simp [specialOracle, largeZero, zeroDown largeZero]
  · by_cases smallZero : small = ∅ ∨ small = {special} <;>
      norm_num [specialOracle, largeZero, smallZero]

def queriedSingletons {n m : ℕ} (trace : List (Query n m)) : Finset (Fin m) :=
  trace.toFinset.biUnion fun query => if query.2.card = 1 then query.2 else ∅

private theorem agree_of_not_mem {n m : ℕ} {trace : List (Query n m)}
  {special : Fin m} (missed : special ∉ queriedSingletons trace) :
  ∀ query ∈ trace, specialOracle special query.1 query.2 = baseline query.1 query.2 := by
  rintro ⟨agent, items⟩ queried
  have different : items ≠ {special} := by
    rintro rfl
    apply missed
    exact Finset.mem_biUnion.mpr ⟨(agent, {special}), List.mem_toFinset.mpr queried, by simp⟩
  simp [specialOracle, baseline, different]

theorem run_eq_baseline_of_not_mem {n m : ℕ} {α : Type} (program : ValueProgram n m α)
    {special : Fin m} (missed : special ∉ queriedSingletons (program.run baseline).2) :
    program.run (specialOracle special) = program.run baseline :=
  ValueProgram.run_eq_of_agree program baseline (specialOracle special) (agree_of_not_mem missed)

private theorem run_eq_of_agree_take {n m budget : ℕ} {α : Type}
    (program : ValueProgram n m α) (reference alternative : HeterogeneousCoverage.Valuation n m)
    (capped : (program.run alternative).2.length ≤ budget)
    (agree : ∀ query ∈ (program.run reference).2.take budget,
      alternative query.1 query.2 = reference query.1 query.2) :
    program.run alternative = program.run reference := by
  induction budget generalizing program with
  | zero =>
    cases program with
    | done output => rfl
    | ask agent items next => simp [ValueProgram.run] at capped
  | succ budget ih =>
    cases program with
    | done output => rfl
    | ask agent items next =>
      have sameAnswer : alternative agent items = reference agent items :=
        agree (agent, items) (by simp [ValueProgram.run])
      have tailAgree : ∀ query ∈ ((next (reference agent items)).run reference).2.take budget,
          alternative query.1 query.2 = reference query.1 query.2 := by
        intro query queried
        exact agree query (by
          simpa only [ValueProgram.run, List.take_succ_cons] using
            List.mem_cons_of_mem (agent, items) queried)
      simp only [ValueProgram.run, sameAnswer, List.length_cons, Nat.succ_le_succ_iff] at capped ⊢
      rw [ih _ capped tailAgree]

theorem run_eq_baseline_of_not_mem_take {n m budget : ℕ} {α : Type}
    (program : ValueProgram n m α) {special : Fin m}
    (capped : (program.run (specialOracle special)).2.length ≤ budget)
    (missed : special ∉ queriedSingletons ((program.run baseline).2.take budget)) :
    program.run (specialOracle special) = program.run baseline :=
  run_eq_of_agree_take program baseline (specialOracle special) capped (agree_of_not_mem missed)

theorem card_queriedSingletons_le {n m : ℕ} (trace : List (Query n m)) :
    (queriedSingletons trace).card ≤ trace.length := by
  calc
    _ ≤ trace.toFinset.card * 1 := by
      unfold queriedSingletons
      apply Finset.card_biUnion_le_card_mul
      intro query _
      split_ifs <;> simp_all
    _ ≤ _ := by simpa using trace.toFinset_card_le

private theorem bundle_sizes {n m : ℕ} {A : Allocation n m} (hbal : IsBalanced A)
    (hnm : n < m) (hm : m < 2 * n) (agent : Fin n) :
    (bundle A agent).card = 1 ∨ (bundle A agent).card = 2 := by
  have hn : 0 < n := by omega
  have floorSize : m / n = 1 := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le hn).mpr (by simpa using hnm.le)
  rcases hbal agent with hlo | hhi
  · exact Or.inl (hlo.trans floorSize)
  · by_cases hmod : m % n = 0
    · exact Or.inl (by simpa [upperSize, floorSize, hmod] using hhi)
    · exact Or.inr (by simpa [upperSize, floorSize, hmod] using hhi)

private theorem mem_bundle {n m : ℕ} {A : Allocation n m} {agent : Fin n} {item : Fin m} :
    item ∈ bundle A agent ↔ A item = agent := by simp [bundle]

private theorem isEFkk_iff_paired {n m k : ℕ} {A : Allocation n m} (hk : k ≤ 1)
  (hbal : IsBalanced A)
    (hnm : n < m) (hm : m < 2 * n) (special : Fin m) :
  IsEFkk k (specialOracle special) A ↔ (bundle A (A special)).card = 2 := by
  have isSingleton : ∀ agent, bundle A agent = {special} → A special = agent := by
    intro agent heq
    exact mem_bundle.mp (by simp [heq])
  have nonempty : ∀ agent, bundle A agent ≠ ∅ := by
    intro agent heq
    rcases bundle_sizes hbal hnm hm agent with hs | hs <;> simp [heq] at hs
  have ownerMem : special ∈ bundle A (A special) := mem_bundle.mpr rfl
  constructor
  · intro fair
    rcases bundle_sizes hbal hnm hm (A special) with hs | hs
    · have singleton : bundle A (A special) = {special} :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ownerMem)
          (by simp [hs]) |>.symm
      obtain ⟨other, hother⟩ : ∃ agent : Fin n, (bundle A agent).card = 2 := by
        by_contra! none
        have sizes (agent : Fin n) : (bundle A agent).card = 1 :=
          (bundle_sizes hbal hnm hm agent).resolve_right (none agent)
        have total := sum_bundle_card A
        simp [sizes] at total
        omega
      obtain ⟨own, theirs, hown, htheirs, comparison⟩ := fair (A special) other
      have ownZero : specialOracle special (A special) (bundle A (A special) \ own) ≤ 0 := by
        have h := (specialOracle_normalizedMonotone special (A special)).2
          (Finset.sdiff_subset : bundle A (A special) \ own ⊆ bundle A (A special))
        simpa only [show specialOracle special (A special) (bundle A (A special)) = 0 by
          simp [specialOracle, singleton]] using h
      have otherNonempty : bundle A other \ theirs ≠ ∅ := by
        intro empty
        have cardLe := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp empty)
        have budget := htheirs.2.trans hk
        omega
      have notSpecial : bundle A other \ theirs ≠ {special} := by
        intro heq
        have hmem : special ∈ bundle A other \ theirs := by simp [heq]
        have owner := mem_bundle.mp (Finset.mem_sdiff.mp hmem).1
        rw [← owner, singleton] at hother
        simp at hother
      have otherOne : specialOracle special (A special) (bundle A other \ theirs) = 1 := by
        simp [specialOracle, otherNonempty, notSpecial]
      rw [otherOne] at comparison
      norm_num at *
      linarith
    · exact hs
  · intro paired observer other
    have full (agent : Fin n) : specialOracle special observer (bundle A agent) = 1 := by
      have notSpecial : bundle A agent ≠ {special} := by
        intro heq
        have owner := isSingleton agent heq
        rw [owner, heq] at paired
        simp at paired
      simp [specialOracle, nonempty agent, notSpecial]
    exact ⟨∅, ∅, by simp [CanDelete], by simp [CanDelete], by simp [full]⟩

theorem isEF_iff_paired {n m : ℕ} {A : Allocation n m} (hbal : IsBalanced A)
    (hnm : n < m) (hm : m < 2 * n) (special : Fin m) :
    IsEFkk 0 (specialOracle special) A ↔ (bundle A (A special)).card = 2 :=
  isEFkk_iff_paired (by decide) hbal hnm hm special

theorem isEF11_iff_paired {n m : ℕ} {A : Allocation n m} (hbal : IsBalanced A)
    (hnm : n < m) (hm : m < 2 * n) (special : Fin m) :
    IsEF11 (specialOracle special) A ↔ (bundle A (A special)).card = 2 :=
  (isEFkk_one_iff _ _).symm.trans (isEFkk_iff_paired le_rfl hbal hnm hm special)

private def pairedItems {n m : ℕ} (A : Allocation n m) : Finset (Fin m) :=
  Finset.univ.filter fun item => (bundle A (A item)).card = 2

private theorem card_pairedItems {n m : ℕ} {A : Allocation n m} (hbal : IsBalanced A)
    (hnm : n < m) (hm : m < 2 * n) : (pairedItems A).card = 2 * (m - n) := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).filter fun agent => (bundle A agent).card = 2
  have sizes (agent : Fin n) : (bundle A agent).card = 1 + (if agent ∈ pairs then 1 else 0) := by
    rcases bundle_sizes hbal hnm hm agent with hs | hs <;> simp [pairs, hs]
  have pairCount : pairs.card = m - n := by
    have total := sum_bundle_card A
    simp only [sizes, Finset.sum_add_distrib] at total
    have indicators : (∑ agent : Fin n, if agent ∈ pairs then 1 else 0) = pairs.card := by
      rw [← Finset.sum_filter]
      simp
    rw [indicators] at total
    simp at total
    omega
  have asUnion : pairedItems A = pairs.biUnion (bundle A) := by
    ext item
    simp only [pairedItems, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_bundle, pairs]
    exact ⟨fun hs => ⟨A item, hs, rfl⟩, fun ⟨_, hs, heq⟩ => heq ▸ hs⟩
  have disjoint : (↑pairs : Set (Fin n)).PairwiseDisjoint (bundle A) := by
    intro first _ second _ different
    exact Finset.disjoint_left.mpr fun _ hfirst hsecond =>
      different ((mem_bundle.mp hfirst).symm.trans (mem_bundle.mp hsecond))
  rw [asUnion, Finset.card_biUnion disjoint]
  calc
    _ = ∑ _agent ∈ pairs, 2 := Finset.sum_congr rfl fun agent hagent =>
      (Finset.mem_filter.mp hagent).2
    _ = 2 * (m - n) := by simp [pairCount, Nat.mul_comm]

open scoped Classical in
theorem card_capped_successes_le {n m budget : ℕ} (hnm : n < m) (hm : m < 2 * n)
    (program : ValueProgram n m (Allocation n m))
    (capped : ∀ special, (program.run (specialOracle special)).2.length ≤ budget) :
    ((Finset.univ : Finset (Fin m)).filter fun special =>
      IsBalanced (program.run (specialOracle special)).1 ∧
      IsEF11 (specialOracle special) (program.run (specialOracle special)).1).card ≤
      budget + 2 * (m - n) := by
  classical
  let history := (program.run baseline).2.take budget
  let tested := queriedSingletons history
  let output := (program.run baseline).1
  let guesses := if IsBalanced output then pairedItems output else ∅
  have testedBound : tested.card ≤ budget :=
    (card_queriedSingletons_le history).trans (List.length_take_le _ _)
  have guessesBound : guesses.card ≤ 2 * (m - n) := by
    by_cases balanced : IsBalanced output
    · simp [guesses, balanced, card_pairedItems balanced hnm hm]
    · simp [guesses, balanced]
  calc
    _ ≤ (tested ∪ guesses).card := by
      apply Finset.card_le_card
      intro special successful
      have success := (Finset.mem_filter.mp successful).2
      by_cases hit : special ∈ tested
      · exact Finset.mem_union.mpr (Or.inl hit)
      · have sameRun := run_eq_baseline_of_not_mem_take program (capped special) hit
        rw [sameRun] at success
        have balanced : IsBalanced output := success.1
        have paired : (bundle output (output special)).card = 2 :=
          (isEF11_iff_paired balanced hnm hm special).mp success.2
        exact Finset.mem_union.mpr (Or.inr (by simp [guesses, balanced, pairedItems, paired]))
    _ ≤ tested.card + guesses.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add testedBound guessesBound


end FairDivision.BF.Addendum.CommonSparsePairs
