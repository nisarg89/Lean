import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

namespace BalancedFairDivision.Addendum.IdenticalItemsRankTwo

theorem exists_weightedMedian {Item : Type*} [Fintype Item]
    (point weight : Item → ℝ)
    (total : ∑ item, weight item = 2) :
    ∃ threshold : ℝ,
      ∑ item ∈ univ.filter (fun item => point item < threshold), weight item ≤ 1 ∧
      ∑ item ∈ univ.filter (fun item => threshold < point item), weight item ≤ 1 := by
  classical
  let cumulative (threshold : ℝ) :=
    ∑ item ∈ univ.filter (fun item => point item ≤ threshold), weight item
  have inhabited : (univ : Finset Item).Nonempty := by
    by_contra notInhabited
    rw [Finset.not_nonempty_iff_eq_empty.mp notInhabited, sum_empty] at total
    linarith
  obtain ⟨top, _, topMax⟩ := exists_max_image univ point inhabited
  have topTotal : cumulative (point top) = 2 := by
    have all : univ.filter (fun item => point item ≤ point top) = univ := by
      ext item
      simp [topMax item (mem_univ item)]
    simpa [cumulative, all] using total
  let eligible := univ.filter (fun item => 1 ≤ cumulative (point item))
  have eligibleNonempty : eligible.Nonempty := by
    refine ⟨top, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [topTotal]
    exact one_le_two
  obtain ⟨median, medianMem, medianMin⟩ := exists_min_image eligible point eligibleNonempty
  refine ⟨point median, ?_, ?_⟩
  · let below := univ.filter (fun item => point item < point median)
    change ∑ item ∈ below, weight item ≤ 1
    by_cases belowNonempty : below.Nonempty
    · obtain ⟨last, lastMem, lastMax⟩ := exists_max_image below point belowNonempty
      have lastBelow := (mem_filter.mp lastMem).2
      have lastNotEligible : last ∉ eligible := fun lastEligible =>
        (not_le_of_gt lastBelow) (medianMin last lastEligible)
      have lastBound : cumulative (point last) < 1 := by
        apply lt_of_not_ge
        intro bound
        exact lastNotEligible (mem_filter.mpr ⟨mem_univ _, bound⟩)
      have same : univ.filter (fun item => point item ≤ point last) = below := by
        ext item
        simp only [mem_filter, mem_univ, true_and, below]
        exact ⟨fun bound => bound.trans_lt lastBelow,
          fun bound => lastMax item (mem_filter.mpr ⟨mem_univ _, bound⟩)⟩
      exact le_of_lt (by simpa only [cumulative, same] using lastBound)
    · rw [Finset.not_nonempty_iff_eq_empty.mp belowNonempty, sum_empty]
      exact zero_le_one
  · have medianBound := (mem_filter.mp medianMem).2
    have split := sum_filter_add_sum_filter_not (s := (univ : Finset Item))
      (fun item => point item ≤ point median) weight
    simp only [not_le, total] at split
    change 1 ≤ ∑ item ∈ univ.filter (fun item => point item ≤ point median),
      weight item at medianBound
    linarith

theorem exists_starPoints {Item : Type*} [Fintype Item]
    (lower upper : Item → Item → ℝ)
    (valid : ∀ center other, other ≠ center → lower center other ≤ upper center other)
    (adjacent : ∀ center left right, left ≠ center → right ≠ center → left ≠ right →
      (Set.Icc (lower center left) (upper center left) ∩
        Set.Icc (lower center right) (upper center right)).Nonempty) :
    ∃ point : Item → ℝ, ∀ center other, other ≠ center →
      point center ∈ Set.Icc (lower center other) (upper center other) := by
  classical
  have witness (center : Item) : ∃ value : ℝ, ∀ other, other ≠ center →
      value ∈ Set.Icc (lower center other) (upper center other) := by
    let neighbors := univ.filter (fun other => other ≠ center)
    by_cases populated : neighbors.Nonempty
    · obtain ⟨last, lastMem, lastMax⟩ := exists_max_image neighbors (lower center) populated
      have lastNe := (mem_filter.mp lastMem).2
      refine ⟨lower center last, fun other otherNe => ⟨?_, ?_⟩⟩
      · exact lastMax other (mem_filter.mpr ⟨mem_univ _, otherNe⟩)
      · by_cases same : last = other
        · subst other
          exact valid center last lastNe
        · obtain ⟨shared, inLast, inOther⟩ := adjacent center last other lastNe otherNe same
          exact inLast.1.trans inOther.2
    · refine ⟨0, fun other otherNe => ?_⟩
      exact (populated ⟨other, mem_filter.mpr ⟨mem_univ _, otherNe⟩⟩).elim
  choose point pointMem using witness
  exact ⟨point, pointMem⟩

noncomputable def medianClass {Item : Type*} (point : Item → ℝ) (threshold : ℝ) (item : Item) :
    Sum Bool Item :=
  if point item < threshold then .inl false
  else if threshold < point item then .inl true else .inr item

theorem exists_threshold_classes {Item : Type*} [Fintype Item]
    (weight : Item → ℝ) (nonneg : ∀ item, 0 ≤ weight item)
    (unit : ∀ item, weight item ≤ 1) (total : ∑ item, weight item = 2)
    (lower upper : Item → Item → ℝ)
    (valid : ∀ center other, other ≠ center → lower center other ≤ upper center other)
    (symmetric : ∀ left right, Set.Icc (lower left right) (upper left right) =
      Set.Icc (lower right left) (upper right left))
    (adjacent : ∀ center left right, left ≠ center → right ≠ center → left ≠ right →
      (Set.Icc (lower center left) (upper center left) ∩
        Set.Icc (lower center right) (upper center right)).Nonempty) : (by
    classical
    exact ∃ (threshold : ℝ) (point : Item → ℝ),
        (∀ center other, other ≠ center →
          point center ∈ Set.Icc (lower center other) (upper center other)) ∧
        (∀ label, ∑ item ∈ univ.filter (fun item => medianClass point threshold item = label),
          weight item ≤ 1) ∧
        (∀ left right, medianClass point threshold left ≠ medianClass point threshold right →
          threshold ∈ Set.Icc (lower left right) (upper left right))) := by
  classical
  obtain ⟨point, pointMem⟩ := exists_starPoints lower upper valid adjacent
  obtain ⟨threshold, below, above⟩ := exists_weightedMedian point weight total
  refine ⟨threshold, point, pointMem, ?_, ?_⟩
  · intro label
    cases label with
    | inl side =>
      cases side
      · have fiber : (univ.filter (fun item => medianClass point threshold item = .inl false)) =
            univ.filter (fun item => point item < threshold) := by
          apply Finset.ext
          intro item
          have labelIff : medianClass point threshold item = .inl false ↔ point item < threshold := by
            unfold medianClass
            split_ifs <;> simp_all
          exact ⟨fun member => mem_filter.mpr ⟨mem_univ _, labelIff.mp (mem_filter.mp member).2⟩,
            fun member => mem_filter.mpr ⟨mem_univ _, labelIff.mpr (mem_filter.mp member).2⟩⟩
        rwa [fiber]
      · have fiber : (univ.filter (fun item => medianClass point threshold item = .inl true)) =
            univ.filter (fun item => threshold < point item) := by
          apply Finset.ext
          intro item
          have labelIff : medianClass point threshold item = .inl true ↔ threshold < point item := by
            unfold medianClass
            split_ifs with belowPoint abovePoint
            · simpa using (not_lt_of_ge belowPoint.le)
            · simp [abovePoint]
            · simp [abovePoint]
          exact ⟨fun member => mem_filter.mpr ⟨mem_univ _, labelIff.mp (mem_filter.mp member).2⟩,
            fun member => mem_filter.mpr ⟨mem_univ _, labelIff.mpr (mem_filter.mp member).2⟩⟩
        rwa [fiber]
    | inr single =>
      have contained : univ.filter (fun item => medianClass point threshold item = .inr single) ⊆
          {single} := by
        intro item mem
        have equal := (mem_filter.mp mem).2
        by_cases lt : point item < threshold <;> by_cases gt : threshold < point item <;>
          simp_all [medianClass]
      exact (sum_le_sum_of_subset_of_nonneg contained (fun item _ _ => nonneg item)).trans
        (by simpa only [sum_singleton] using unit single)
  · intro left right different
    have distinct : left ≠ right := fun equal => different (congrArg _ equal)
    have leftMem := pointMem left right distinct.symm
    have rightMem := pointMem right left distinct
    rw [← symmetric left right] at rightMem
    constructor
    · by_contra notLower
      have lt := lt_of_not_ge notLower
      have leftAbove := lt.trans_le leftMem.1
      have rightAbove := lt.trans_le rightMem.1
      exact different (by simp [medianClass, leftAbove, rightAbove,
        not_lt_of_ge leftAbove.le, not_lt_of_ge rightAbove.le])
    · by_contra notUpper
      have gt := lt_of_not_ge notUpper
      exact different (by simp [medianClass, leftMem.2.trans_lt gt, rightMem.2.trans_lt gt])

def CrossClassPair {Item Label : Type*} (classOf : Item → Label) (base : Set Item) : Prop :=
  ∃ left right, classOf left ≠ classOf right ∧ base = {left, right}

theorem exists_crossClass_matroid {Item Label : Type*} [Fintype Item]
    (classOf : Item → Label) (weight : Item → ℝ) (total : ∑ item, weight item = 2)
    (capacity : by
      classical
      exact ∀ label, ∑ item ∈ univ.filter (fun item => classOf item = label), weight item ≤ 1) :
    ∃ matroid : Matroid Item, matroid.E = Set.univ ∧ matroid.eRank = 2 ∧
      ∀ base, matroid.IsBase base ↔ CrossClassPair classOf base := by
  classical
  have inhabited : (univ : Finset Item).Nonempty := by
    by_contra notInhabited
    rw [Finset.not_nonempty_iff_eq_empty.mp notInhabited, sum_empty] at total
    linarith
  obtain ⟨first, _⟩ := inhabited
  have otherExists : ∃ other, classOf first ≠ classOf other := by
    by_contra noOther
    have all : univ.filter (fun item => classOf item = classOf first) = univ := by
      apply Finset.filter_true_of_mem
      intro item _
      exact (not_ne_iff.mp (fun distinct => noOther ⟨item, distinct⟩)).symm
    have bound := capacity (classOf first)
    rw [all, total] at bound
    linarith
  obtain ⟨other, different⟩ := otherExists
  have baseExists : ∃ base, CrossClassPair classOf base :=
    ⟨{first, other}, first, other, different, rfl⟩
  have removeFirst (removed keep : Item) (distinct : removed ≠ keep) :
      ({removed, keep} : Set Item) \ {removed} = {keep} := by
    ext item
    by_cases same : item = removed
    · simp [same, distinct]
    · simp [same]
  have exchange : Matroid.ExchangeProperty (CrossClassPair classOf) := by
    rintro _ _ ⟨left, right, leftRight, rfl⟩ ⟨third, fourth, thirdFourth, rfl⟩ removed removedMem
    have remaining : ∃ keep : Item, ({left, right} : Set Item) \ {removed} = {keep} := by
      have removedCases : removed = left ∨ removed = right := by simpa using removedMem.1
      rcases removedCases with removedLeft | removedRight
      · rw [removedLeft]
        exact ⟨right, removeFirst left right (fun same => leftRight (congrArg classOf same))⟩
      · rw [removedRight, Set.pair_comm]
        exact ⟨left, removeFirst right left (fun same => leftRight (congrArg classOf same.symm))⟩
    obtain ⟨keep, rest⟩ := remaining
    have replacement : ∃ added ∈ ({third, fourth} : Set Item), classOf added ≠ classOf keep := by
      by_cases same : classOf third = classOf keep
      · exact ⟨fourth, by simp, fun equal => thirdFourth (same.trans equal.symm)⟩
      · exact ⟨third, by simp, same⟩
    obtain ⟨added, addedMem, addedClass⟩ := replacement
    refine ⟨added, ⟨addedMem, ?_⟩, added, keep, addedClass, ?_⟩
    · intro inOld
      have notRemoved : added ≠ removed := fun same => removedMem.2 (same ▸ addedMem)
      have keepMem : added ∈ ({keep} : Set Item) := by
        rw [← rest]
        exact ⟨inOld, by simpa using notRemoved⟩
      exact addedClass (congrArg classOf (Set.mem_singleton_iff.mp keepMem))
    · rw [rest]
  let matroid := Matroid.ofIsBaseOfFinite Set.finite_univ (CrossClassPair classOf)
    baseExists exchange (fun _ _ => Set.subset_univ _)
  have baseIff (base : Set Item) : matroid.IsBase base ↔ CrossClassPair classOf base := Iff.rfl
  have rank := ((baseIff {first, other}).mpr ⟨first, other, different, rfl⟩).encard_eq_eRank
  have distinct : first ≠ other := fun equal => different (congrArg classOf equal)
  exact ⟨matroid, rfl, by simpa only [Set.encard_pair distinct] using rank.symm, baseIff⟩


end BalancedFairDivision.Addendum.IdenticalItemsRankTwo
