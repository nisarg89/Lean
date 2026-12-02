import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Relation

namespace FairDivision.BF.Addendum.PoolExchangeConnectivity

open Finset

abbrev interval (lo hi : ℕ) : Finset ℕ := Ico lo hi

def TwoIntervals (base : Finset ℕ) : Prop :=
  ∃ lo hi start finish : ℕ, base = interval lo hi ∪ interval start finish

structure Exchange (left right : Finset ℕ) : Prop where
  remove_one : (left \ right).card = 1
  add_one : (right \ left).card = 1
  left_intervals : TwoIntervals left
  right_intervals : TwoIntervals right
  union_intervals : TwoIntervals (left ∪ right)
  inter_intervals : TwoIntervals (left ∩ right)

theorem Exchange.symm {left right : Finset ℕ} (step : Exchange left right) :
    Exchange right left :=
  ⟨step.add_one, step.remove_one, step.right_intervals, step.left_intervals,
    by simpa only [union_comm] using step.union_intervals,
    by simpa only [inter_comm] using step.inter_intervals⟩

private theorem slide_left (fixed : Finset ℕ) (fixedIntervals :
    ∃ lo hi, fixed = interval lo hi) {start finish : ℕ} (nonempty : start < finish)
  (firstFree : start ∉ fixed) (lastFree : finish ∉ fixed) :
    Exchange (fixed ∪ interval (start + 1) (finish + 1))
      (fixed ∪ interval start finish) := by
  obtain ⟨lo, hi, rfl⟩ := fixedIntervals
  have dropLast : (interval lo hi ∪ interval (start + 1) (finish + 1)) \
      (interval lo hi ∪ interval start finish) = {finish} := by
    ext item
    simp only [mem_Ico, not_and_or, not_le, not_lt] at lastFree
    simp only [mem_sdiff, mem_union, mem_Ico, mem_singleton]
    omega
  have addFirst : (interval lo hi ∪ interval start finish) \
      (interval lo hi ∪ interval (start + 1) (finish + 1)) = {start} := by
    ext item
    simp only [mem_Ico, not_and_or, not_le, not_lt] at firstFree
    simp only [mem_sdiff, mem_union, mem_Ico, mem_singleton]
    omega
  refine ⟨?_, by rw [addFirst, card_singleton], ⟨lo, hi, _, _, rfl⟩,
    ⟨lo, hi, _, _, rfl⟩, ⟨lo, hi, start, finish + 1, ?_⟩,
    ⟨lo, hi, start + 1, finish, ?_⟩⟩
  · rw [dropLast, card_singleton]
  · ext item
    simp only [mem_union, mem_Ico]
    omega
  · ext item
    simp only [mem_inter, mem_union, mem_Ico]
    omega

def PoolStep (stock left right : Finset ℕ) : Prop :=
  left ⊆ stock ∧ right ⊆ stock ∧ Exchange left right

abbrev PoolPath (stock : Finset ℕ) := Relation.ReflTransGen (PoolStep stock)

theorem PoolPath.reverse {stock left right : Finset ℕ} (path : PoolPath stock left right) :
    PoolPath stock right left := by
  induction path with
  | refl => exact .refl
  | tail _ step reverse =>
    have back : PoolStep stock _ _ := ⟨step.2.1, step.1, step.2.2.symm⟩
    exact (Relation.ReflTransGen.single back).trans reverse

private theorem interval_subset {lo hi start finish : ℕ} (lower : lo ≤ start)
    (upper : finish ≤ hi) : interval start finish ⊆ interval lo hi := by
  intro item member
  simp only [mem_Ico] at member ⊢
  omega

theorem component_path (stock fixed : Finset ℕ) (fixedSingle : ∃ lo hi, fixed = interval lo hi)
    (fixedInside : fixed ⊆ stock) (anchor offset len : ℕ)
    (trackInside : interval anchor (anchor + offset + len) ⊆ stock)
    (trackFree : Disjoint fixed (interval anchor (anchor + offset + len))) :
    PoolPath stock (fixed ∪ interval (anchor + offset) (anchor + offset + len))
      (fixed ∪ interval anchor (anchor + len)) := by
  by_cases empty : len = 0
  · subst len
    simp
    exact .refl
  induction offset with
  | zero => simpa using (Relation.ReflTransGen.refl :
      PoolPath stock (fixed ∪ interval anchor (anchor + len)) _)
  | succ offset ih =>
    have within : interval anchor (anchor + offset + len) ⊆
        interval anchor (anchor + (offset + 1) + len) := interval_subset le_rfl (by omega)
    have startFree : anchor + offset ∉ fixed := fun member =>
      Finset.disjoint_left.mp trackFree member (mem_Ico.mpr (by omega))
    have endFree : anchor + offset + len ∉ fixed := fun member =>
      Finset.disjoint_left.mp trackFree member (mem_Ico.mpr (by omega))
    have edge := slide_left fixed fixedSingle (show anchor + offset < anchor + offset + len by
      omega) startFree endFree
    have edge' : Exchange (fixed ∪ interval (anchor + (offset + 1))
        (anchor + (offset + 1) + len)) (fixed ∪ interval (anchor + offset)
          (anchor + offset + len)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using edge
    exact (Relation.ReflTransGen.single ⟨union_subset fixedInside
      ((interval_subset (by omega) le_rfl).trans trackInside), union_subset fixedInside
      ((interval_subset (by omega) le_rfl).trans (within.trans trackInside)), edge'⟩).trans
        (ih (within.trans trackInside) (trackFree.mono_right within))

private theorem insert_neighbor_interval {near item lo hi : ℕ}
    (occupied : near ∈ interval lo hi) (missing : item ∉ interval lo hi)
    (adjacent : near + 1 = item ∨ item + 1 = near) :
    ∃ start finish, insert item (interval lo hi) = interval start finish := by
  simp only [mem_Ico, not_and_or, not_le, not_lt] at occupied missing
  rcases adjacent with after | before
  · refine ⟨lo, hi + 1, ?_⟩
    ext index
    simp only [mem_insert, mem_Ico]
    omega
  · refine ⟨item, hi, ?_⟩
    ext index
    simp only [mem_insert, mem_Ico]
    omega

private theorem insert_neighbor {base : Finset ℕ} (shape : TwoIntervals base)
    {near item : ℕ} (occupied : near ∈ base) (missing : item ∉ base)
    (adjacent : near + 1 = item ∨ item + 1 = near) : TwoIntervals (insert item base) := by
  obtain ⟨lo, hi, start, finish, rfl⟩ := shape
  simp only [mem_union, not_or] at occupied missing
  rcases occupied with left | right
  · obtain ⟨newLo, newHi, updated⟩ := insert_neighbor_interval left missing.1 adjacent
    refine ⟨newLo, newHi, start, finish, ?_⟩
    rw [← updated, insert_union]
  · obtain ⟨newLo, newHi, updated⟩ := insert_neighbor_interval right missing.2 adjacent
    refine ⟨newLo, newHi, lo, hi, ?_⟩
    rw [← updated, insert_union, union_comm]

private theorem uniform_interval {base : Finset ℕ} {lo hi : ℕ}
    (agree : ∀ item, lo ≤ item → item + 1 < hi → (item ∈ base ↔ item + 1 ∈ base)) :
    interval lo hi ⊆ base ∨ Disjoint base (interval lo hi) := by
  have atOffset (offset : ℕ) : lo + offset < hi → (lo + offset ∈ base ↔ lo ∈ base) := by
    induction offset with
    | zero => simp
    | succ offset ih =>
      intro upper
      exact (agree (lo + offset) (by omega) (by omega)).symm.trans (ih (by omega))
  have same (item : ℕ) (member : item ∈ interval lo hi) : item ∈ base ↔ lo ∈ base := by
    obtain ⟨lower, upper⟩ := mem_Ico.mp member
    simpa only [Nat.add_sub_of_le lower] using atOffset (item - lo) (by omega)
  by_cases first : lo ∈ base
  · exact Or.inl fun item member => (same item member).mpr first
  · exact Or.inr (Finset.disjoint_left.mpr fun {item} taken member =>
      first ((same item member).mp taken))

private theorem insert_in_empty_component {base : Finset ℕ} {item lo hi start finish : ℕ}
    (inside : base ⊆ interval lo hi ∪ interval start finish)
    (empty : Disjoint base (interval lo hi))
    (other : interval start finish ⊆ base ∨ Disjoint base (interval start finish)) :
    TwoIntervals (insert item base) := by
  have subsetOther : base ⊆ interval start finish := by
    intro index member
    exact (mem_union.mp (inside member)).resolve_left (Finset.disjoint_left.mp empty member)
  rcases other with full | vacant
  · have equal := Finset.Subset.antisymm subsetOther full
    refine ⟨item, item + 1, start, finish, ?_⟩
    rw [equal]
    ext index
    simp only [mem_insert, mem_union, mem_Ico]
    omega
  · have equal : base = ∅ := by
      ext index
      exact iff_of_false (fun member => Finset.disjoint_left.mp vacant member
        (subsetOther member)) (by simp)
    refine ⟨item, item + 1, 0, 0, ?_⟩
    simp [equal, Nat.Ico_succ_singleton]

theorem extend_real {stock base : Finset ℕ} (stockShape : TwoIntervals stock)
    (baseShape : TwoIntervals base) (inside : base ⊆ stock) (proper : base ≠ stock) :
    ∃ item ∈ stock, item ∉ base ∧ TwoIntervals (insert item base) := by
  classical
  by_cases boundary : ∃ item ∈ stock, item ∉ base ∧
      ∃ near ∈ base, near + 1 = item ∨ item + 1 = near
  · obtain ⟨item, member, missing, near, occupied, adjacent⟩ := boundary
    exact ⟨item, member, missing, insert_neighbor baseShape occupied missing adjacent⟩
  have agree (item : ℕ) (here : item ∈ stock) (next : item + 1 ∈ stock) :
      item ∈ base ↔ item + 1 ∈ base := by
    constructor
    · intro taken
      by_contra missing
      exact boundary ⟨item + 1, next, missing, item, taken, Or.inl rfl⟩
    · intro taken
      by_contra missing
      exact boundary ⟨item, here, missing, item + 1, taken, Or.inr rfl⟩
  have missingExists : ∃ item ∈ stock, item ∉ base := by
    by_contra absent
    apply proper (Finset.Subset.antisymm inside ?_)
    intro item member
    by_contra missing
    exact absent ⟨item, member, missing⟩
  obtain ⟨item, member, missing⟩ := missingExists
  obtain ⟨lo, hi, start, finish, rfl⟩ := stockShape
  have uniformLeft : interval lo hi ⊆ base ∨ Disjoint base (interval lo hi) :=
    uniform_interval fun index lower upper => agree index
      (mem_union_left _ (mem_Ico.mpr (by omega))) (mem_union_left _ (mem_Ico.mpr (by omega)))
  have uniformRight : interval start finish ⊆ base ∨ Disjoint base (interval start finish) :=
    uniform_interval fun index lower upper => agree index
      (mem_union_right _ (mem_Ico.mpr (by omega))) (mem_union_right _ (mem_Ico.mpr (by omega)))
  refine ⟨item, member, missing, ?_⟩
  rcases mem_union.mp member with left | right
  · exact insert_in_empty_component inside (uniformLeft.resolve_left (fun full => missing (full left)))
      uniformRight
  · exact insert_in_empty_component (by simpa only [union_comm] using inside)
      (uniformRight.resolve_left (fun full => missing (full right))) uniformLeft

private theorem ordered_shape {base : Finset ℕ} (shape : TwoIntervals base) :
    ∃ lo hi start finish : ℕ, lo ≤ hi ∧ hi ≤ start ∧ start ≤ finish ∧
      (hi < start ∨ start = finish) ∧ base = interval lo hi ∪ interval start finish := by
  have single (lo hi : ℕ) (ordered : lo ≤ hi) :
      ∃ low high start finish : ℕ, low ≤ high ∧ high ≤ start ∧ start ≤ finish ∧
        (high < start ∨ start = finish) ∧
        interval lo hi = interval low high ∪ interval start finish :=
    ⟨lo, hi, hi, hi, ordered, le_rfl, le_rfl, Or.inr rfl, by simp⟩
  have orderedUnion (lo hi start finish : ℕ) (left : lo ≤ hi) (right : start ≤ finish)
      (order : lo ≤ start) :
      ∃ low high first last : ℕ, low ≤ high ∧ high ≤ first ∧ first ≤ last ∧
        (high < first ∨ first = last) ∧
        interval lo hi ∪ interval start finish = interval low high ∪ interval first last := by
    by_cases gap : hi < start
    · exact ⟨lo, hi, start, finish, left, gap.le, right, Or.inl gap, rfl⟩
    · have merged : interval lo hi ∪ interval start finish = interval lo (max hi finish) := by
        ext item
        simp only [mem_union, mem_Ico]
        omega
      rw [merged]
      exact single _ _ (left.trans (le_max_left _ _))
  obtain ⟨lo, hi, start, finish, rfl⟩ := shape
  by_cases left : lo < hi
  · by_cases right : start < finish
    · rcases le_total lo start with order | order
      · exact orderedUnion _ _ _ _ left.le right.le order
      · rw [union_comm]
        exact orderedUnion _ _ _ _ right.le left.le order
    · simpa [interval, Finset.Ico_eq_empty_of_le (Nat.le_of_not_gt right)] using single lo hi left.le
  · by_cases right : start < finish
    · simpa [interval, Finset.Ico_eq_empty_of_le (Nat.le_of_not_gt left)] using single start finish right.le
    · have noItems : interval lo hi ∪ interval start finish = ∅ := by
        simp [interval, Finset.Ico_eq_empty_of_le (Nat.le_of_not_gt left),
          Finset.Ico_eq_empty_of_le (Nat.le_of_not_gt right)]
      rw [noItems]
      exact ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, Or.inr rfl, by simp⟩

private theorem interval_bounds {lo hi start finish : ℕ} (nonempty : start < finish)
    (inside : interval start finish ⊆ interval lo hi) : lo ≤ start ∧ finish ≤ hi := by
  have lower := (mem_Ico.mp (inside (mem_Ico.mpr ⟨le_rfl, nonempty⟩))).1
  have upper := (mem_Ico.mp (inside (mem_Ico.mpr (show start ≤ finish - 1 ∧ finish - 1 < finish
    by omega)))).2
  exact ⟨lower, by omega⟩

private theorem slide_between (stock fixed : Finset ℕ) (shape : ∃ lo hi, fixed = interval lo hi)
    (fixedInside : fixed ⊆ stock) {anchor start finish : ℕ} (lower : anchor ≤ start)
    (ordered : start ≤ finish) (track : interval anchor finish ⊆ stock)
    (free : Disjoint fixed (interval anchor finish)) :
    PoolPath stock (fixed ∪ interval start finish) (fixed ∪ interval anchor (anchor + (finish - start))) := by
  have atStart : anchor + (start - anchor) = start := by omega
  have atFinish : anchor + (start - anchor) + (finish - start) = finish := by omega
  have atEnd : start + (finish - start) = finish := by omega
  simpa only [atStart, atEnd] using component_path stock fixed shape fixedInside anchor
    (start - anchor) (finish - start) (by simpa only [atFinish] using track)
    (by simpa only [atFinish] using free)

private theorem interval_disjoint {lo hi start finish : ℕ} (order : hi ≤ start) :
    Disjoint (interval lo hi) (interval start finish) := by
  apply Finset.disjoint_left.mpr
  intro item left right
  simp only [mem_Ico] at left right
  omega

private theorem interval_to_prefix {stock : Finset ℕ} {lo hi start finish : ℕ}
    (room : interval lo hi ⊆ stock) (lower : lo ≤ start) (ordered : start ≤ finish)
    (upper : finish ≤ hi) :
    PoolPath stock (interval start finish) (interval lo (lo + (finish - start))) := by
  simpa only [empty_union] using slide_between stock ∅ ⟨0, 0, by simp⟩ (empty_subset _)
    lower ordered ((interval_subset le_rfl upper).trans room) (by simp)

private theorem one_block_prefix {stock base : Finset ℕ} {lo hi : ℕ}
    (room : interval lo hi ⊆ stock) (inside : base ⊆ interval lo hi) (shape : TwoIntervals base) :
    PoolPath stock base (interval lo (lo + base.card)) := by
  obtain ⟨left, mid, start, finish, leftOrder, split, rightOrder, _, rfl⟩ := ordered_shape shape
  have lowerInside : interval left mid ⊆ interval lo hi := fun _ member => inside (mem_union_left _ member)
  have upperInside : interval start finish ⊆ interval lo hi := fun _ member => inside (mem_union_right _ member)
  have count : (interval left mid ∪ interval start finish).card = mid - left + (finish - start) := by
    simp [card_union_of_disjoint (interval_disjoint split), interval, Nat.card_Ico]
  by_cases first : left < mid
  · obtain ⟨lower, middle⟩ := interval_bounds first lowerInside
    by_cases second : start < finish
    · have upper := (interval_bounds second upperInside).2
      have join := slide_between stock (interval left mid) ⟨left, mid, rfl⟩
        (lowerInside.trans room) split rightOrder
        ((interval_subset (by omega) upper).trans room) (interval_disjoint le_rfl)
      have merged : interval left mid ∪ interval mid (mid + (finish - start)) =
          interval left (mid + (finish - start)) := by
        ext item
        simp only [mem_union, mem_Ico]
        omega
      rw [merged] at join
      rw [count, show mid - left + (finish - start) = mid + (finish - start) - left by omega]
      exact join.trans (interval_to_prefix room lower (by omega) (by omega))
    · have vacant : interval start finish = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      simpa [vacant, interval, Nat.card_Ico] using interval_to_prefix room lower leftOrder middle
  · have vacant : interval left mid = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    by_cases second : start < finish
    · obtain ⟨lower, upper⟩ := interval_bounds second upperInside
      simpa [vacant, interval, Nat.card_Ico] using interval_to_prefix room lower rightOrder upper
    · have vacant' : interval start finish = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      simp only [vacant, vacant', empty_union, card_empty, Nat.add_zero]
      simpa using (Relation.ReflTransGen.refl : PoolPath stock ∅ ∅)

theorem connected_one_interval {lo hi : ℕ} {left right : Finset ℕ}
    (leftInside : left ⊆ interval lo hi) (rightInside : right ⊆ interval lo hi)
    (leftShape : TwoIntervals left) (rightShape : TwoIntervals right) (same : left.card = right.card) :
    PoolPath (interval lo hi) left right := by
  have leftPath := one_block_prefix (stock := interval lo hi) (Subset.refl _) leftInside leftShape
  have rightPath := one_block_prefix (stock := interval lo hi) (Subset.refl _) rightInside rightShape
  rw [same] at leftPath
  exact leftPath.trans rightPath.reverse

private def prefixPair (lo start leftCount rightCount : ℕ) : Finset ℕ :=
  interval lo (lo + leftCount) ∪ interval start (start + rightCount)

private theorem interval_in_either {lo hi start finish low high : ℕ} (gap : hi < start)
    (nonempty : low < high) (sub : interval low high ⊆ interval lo hi ∪ interval start finish) :
    interval low high ⊆ interval lo hi ∨ interval low high ⊆ interval start finish := by
  have first := mem_union.mp (sub (mem_Ico.mpr ⟨le_rfl, nonempty⟩ : low ∈ interval low high))
  rcases first with left | right
  · obtain ⟨lower, beforeGap⟩ := mem_Ico.mp left
    have upper : high ≤ hi := by
      by_contra beyond
      have hit := sub (mem_Ico.mpr (show low ≤ hi ∧ hi < high by omega))
      simp only [mem_union, mem_Ico] at hit
      omega
    exact Or.inl (interval_subset lower upper)
  · have lower := (mem_Ico.mp right).1
    have hit := sub (mem_Ico.mpr (show low ≤ high - 1 ∧ high - 1 < high by omega))
    simp only [mem_union, mem_Ico] at hit
    exact Or.inr (interval_subset lower (by omega))

private theorem transfer_prefix {lo hi start finish leftCount rightCount : ℕ}
    (gap : hi < start) (space : lo + leftCount < hi) (inside : start + rightCount + 1 ≤ finish) :
    PoolStep (interval lo hi ∪ interval start finish)
      (prefixPair lo start leftCount (rightCount + 1))
      (prefixPair lo start (leftCount + 1) rightCount) := by
  have remove : prefixPair lo start leftCount (rightCount + 1) \
      prefixPair lo start (leftCount + 1) rightCount = {start + rightCount} := by
    ext item
    simp only [prefixPair, mem_sdiff, mem_union, mem_Ico, mem_singleton]
    omega
  have add : prefixPair lo start (leftCount + 1) rightCount \
      prefixPair lo start leftCount (rightCount + 1) = {lo + leftCount} := by
    ext item
    simp only [prefixPair, mem_sdiff, mem_union, mem_Ico, mem_singleton]
    omega
  refine ⟨union_subset_union (interval_subset le_rfl (by omega)) (interval_subset le_rfl (by omega)),
    union_subset_union (interval_subset le_rfl (by omega)) (interval_subset le_rfl (by omega)),
    ⟨by rw [remove, card_singleton], by rw [add, card_singleton], ⟨lo, _, start, _, rfl⟩,
      ⟨lo, _, start, _, rfl⟩, ⟨lo, lo + leftCount + 1, start, start + rightCount + 1, ?_⟩,
      ⟨lo, lo + leftCount, start, start + rightCount, ?_⟩⟩⟩
  · ext item
    simp only [prefixPair, mem_union, mem_Ico]
    omega
  · ext item
    simp only [prefixPair, mem_inter, mem_union, mem_Ico]
    omega

private theorem prefix_pair_path {lo hi start finish : ℕ} (gap : hi < start)
    (ordered : lo ≤ hi) (leftCount rightCount : ℕ)
    (leftFits : leftCount ≤ hi - lo) (rightFits : rightCount ≤ finish - start) :
    PoolPath (interval lo hi ∪ interval start finish) (prefixPair lo start leftCount rightCount)
      (prefixPair lo start (min (leftCount + rightCount) (hi - lo)) (leftCount + rightCount - (hi - lo))) := by
  induction rightCount generalizing leftCount with
  | zero =>
    simpa only [Nat.add_zero, min_eq_left leftFits, Nat.sub_eq_zero_of_le leftFits] using
      (Relation.ReflTransGen.refl : PoolPath (interval lo hi ∪ interval start finish)
        (prefixPair lo start leftCount 0) _)
  | succ rightCount ih =>
    by_cases space : leftCount < hi - lo
    · have step := transfer_prefix (lo := lo) (hi := hi) (start := start) (finish := finish)
        (leftCount := leftCount) (rightCount := rightCount) gap (by omega) (by omega)
      have total : leftCount + 1 + rightCount = leftCount + (rightCount + 1) := by omega
      exact (Relation.ReflTransGen.single step).trans (by
        simpa only [total] using ih (leftCount + 1) (by omega) (by omega))
    · have filled : min (leftCount + (rightCount + 1)) (hi - lo) = leftCount := by omega
      have rest : leftCount + (rightCount + 1) - (hi - lo) = rightCount + 1 := by omega
      rw [filled, rest]

private theorem two_block_prefix {lo hi start finish : ℕ} {base : Finset ℕ}
    (lowOrder : lo ≤ hi) (gap : hi < start)
    (inside : base ⊆ interval lo hi ∪ interval start finish) (shape : TwoIntervals base) :
    PoolPath (interval lo hi ∪ interval start finish) base
      (prefixPair lo start (min base.card (hi - lo)) (base.card - (hi - lo))) := by
  have onlyLeft (sub : base ⊆ interval lo hi) : PoolPath (interval lo hi ∪ interval start finish)
      base (prefixPair lo start (min base.card (hi - lo)) (base.card - (hi - lo))) := by
    have count : base.card ≤ hi - lo := by simpa [interval, Nat.card_Ico] using card_le_card sub
    simpa [prefixPair, min_eq_left count, Nat.sub_eq_zero_of_le count] using
      one_block_prefix (subset_union_left (s₁ := interval lo hi) (s₂ := interval start finish)) sub shape
  have onlyRight (sub : base ⊆ interval start finish) : PoolPath (interval lo hi ∪ interval start finish)
      base (prefixPair lo start (min base.card (hi - lo)) (base.card - (hi - lo))) := by
    have count : base.card ≤ finish - start := by simpa [interval, Nat.card_Ico] using card_le_card sub
    have path : PoolPath (interval lo hi ∪ interval start finish) base (prefixPair lo start 0 base.card) := by
      simpa [prefixPair] using
        one_block_prefix (subset_union_right (s₁ := interval lo hi) (s₂ := interval start finish)) sub shape
    exact path.trans (by simpa using prefix_pair_path gap lowOrder 0 base.card (by omega) count)
  obtain ⟨low, mid, high, last, leftOrder, split, rightOrder, _, eq⟩ := ordered_shape shape
  have lowSub : interval low mid ⊆ interval lo hi ∪ interval start finish :=
    fun _ member => inside (eq ▸ mem_union_left _ member)
  have highSub : interval high last ⊆ interval lo hi ∪ interval start finish :=
    fun _ member => inside (eq ▸ mem_union_right _ member)
  by_cases first : low < mid
  · by_cases second : high < last
    · rcases interval_in_either gap first lowSub with lowLeft | lowRight
      · rcases interval_in_either gap second highSub with highLeft | highRight
        · exact onlyLeft (eq ▸ union_subset lowLeft highLeft)
        · obtain ⟨lowIn, midIn⟩ := interval_bounds first lowLeft
          obtain ⟨highIn, lastIn⟩ := interval_bounds second highRight
          have moveFirst := slide_between (interval lo hi ∪ interval start finish) (interval high last)
            ⟨high, last, rfl⟩ highSub lowIn leftOrder
            ((interval_subset le_rfl midIn).trans subset_union_left) (interval_disjoint split).symm
          have moveSecond := slide_between (interval lo hi ∪ interval start finish)
            (interval lo (lo + (mid - low))) ⟨lo, _, rfl⟩
            ((interval_subset le_rfl (by omega : lo + (mid - low) ≤ hi)).trans subset_union_left)
            highIn rightOrder ((interval_subset le_rfl lastIn).trans subset_union_right)
            (interval_disjoint (by omega))
          have count : base.card = mid - low + (last - high) := by
            rw [eq]
            simp [card_union_of_disjoint (interval_disjoint split), interval, Nat.card_Ico]
          have firstPath : PoolPath (interval lo hi ∪ interval start finish) base
              (interval lo (lo + (mid - low)) ∪ interval high last) := by
            rw [eq, union_comm (interval low mid), union_comm (interval lo (lo + (mid - low)))]
            exact moveFirst
          rw [count]
          exact (firstPath.trans moveSecond).trans
            (prefix_pair_path gap lowOrder (mid - low) (last - high) (by omega) (by omega))
      · rcases interval_in_either gap second highSub with highLeft | highRight
        · have below := (interval_bounds second highLeft).2
          have above := (interval_bounds first lowRight).1
          omega
        · exact onlyRight (eq ▸ union_subset lowRight highRight)
    · have single : base = interval low mid := by
        rw [eq, show interval high last = ∅ from Finset.Ico_eq_empty_of_le (by omega), union_empty]
      rcases interval_in_either gap first lowSub with left | right
      · exact onlyLeft (single ▸ left)
      · exact onlyRight (single ▸ right)
  · have single : base = interval high last := by
      rw [eq, show interval low mid = ∅ from Finset.Ico_eq_empty_of_le (by omega), empty_union]
    by_cases second : high < last
    · rcases interval_in_either gap second highSub with left | right
      · exact onlyLeft (single ▸ left)
      · exact onlyRight (single ▸ right)
    · exact onlyLeft (by rw [single, show interval high last = ∅ from Finset.Ico_eq_empty_of_le (by omega)]; simp)

theorem connected {stock left right : Finset ℕ} (stockShape : TwoIntervals stock)
    (leftInside : left ⊆ stock) (rightInside : right ⊆ stock)
    (leftShape : TwoIntervals left) (rightShape : TwoIntervals right) (same : left.card = right.card) :
    PoolPath stock left right := by
  obtain ⟨lo, hi, start, finish, lower, _, _, gap | empty, equal⟩ := ordered_shape stockShape
  · subst stock
    have leftPath := two_block_prefix lower gap leftInside leftShape
    have rightPath := two_block_prefix lower gap rightInside rightShape
    rw [same] at leftPath
    exact leftPath.trans rightPath.reverse
  · have single : stock = interval lo hi := by simp [equal, empty]
    rw [single] at leftInside rightInside ⊢
    exact connected_one_interval leftInside rightInside leftShape rightShape same

structure AugmentedBase where
  real : Finset ℕ
  dummy : Bool

structure ValidBase (stock : Finset ℕ) (credit : Bool) (rank : ℕ) (base : AugmentedBase) : Prop where
  inside : base.real ⊆ stock
  intervals : TwoIntervals base.real
  allowed : base.dummy = true → credit = true
  card_eq : base.real.card + (if base.dummy then 1 else 0) = rank

inductive AugmentedExchange : AugmentedBase → AugmentedBase → Prop
  | real (dummy : Bool) {left right : Finset ℕ} (step : Exchange left right) :
      AugmentedExchange ⟨left, dummy⟩ ⟨right, dummy⟩
  | dropDummy {base : Finset ℕ} {item : ℕ} (fresh : item ∉ base) :
      AugmentedExchange ⟨base, true⟩ ⟨insert item base, false⟩
  | takeDummy {base : Finset ℕ} {item : ℕ} (fresh : item ∉ base) :
      AugmentedExchange ⟨insert item base, false⟩ ⟨base, true⟩

def AugmentedStep (stock : Finset ℕ) (credit : Bool) (rank : ℕ) (left right : AugmentedBase) : Prop :=
  ValidBase stock credit rank left ∧ ValidBase stock credit rank right ∧ AugmentedExchange left right

abbrev AugmentedPath (stock : Finset ℕ) (credit : Bool) (rank : ℕ) :=
  Relation.ReflTransGen (AugmentedStep stock credit rank)

private theorem AugmentedExchange.symm {left right : AugmentedBase}
    (step : AugmentedExchange left right) : AugmentedExchange right left := by
  cases step with
  | real dummy step => exact .real dummy step.symm
  | dropDummy fresh => exact .takeDummy fresh
  | takeDummy fresh => exact .dropDummy fresh

theorem AugmentedStep.intervals {stock : Finset ℕ} {credit : Bool} {rank : ℕ} {left right : AugmentedBase}
    (step : AugmentedStep stock credit rank left right) :
    TwoIntervals (left.real ∪ right.real) ∧ TwoIntervals (left.real ∩ right.real) := by
  obtain ⟨leftValid, rightValid, move⟩ := step
  cases move with
  | real _ edge => exact ⟨edge.union_intervals, edge.inter_intervals⟩
  | @dropDummy base item _ =>
    have sub := subset_insert item base
    change TwoIntervals (base ∪ insert item base) ∧ TwoIntervals (base ∩ insert item base)
    rw [union_eq_right.mpr sub, inter_eq_left.mpr sub]
    exact ⟨rightValid.intervals, leftValid.intervals⟩
  | @takeDummy base item _ =>
    have sub := subset_insert item base
    change TwoIntervals (insert item base ∪ base) ∧ TwoIntervals (insert item base ∩ base)
    rw [union_eq_left.mpr sub, inter_eq_right.mpr sub]
    exact ⟨leftValid.intervals, rightValid.intervals⟩

private theorem AugmentedPath.reverse {stock : Finset ℕ} {credit : Bool} {rank : ℕ} {left right : AugmentedBase}
    (path : AugmentedPath stock credit rank left right) : AugmentedPath stock credit rank right left := by
  induction path with
  | refl => exact .refl
  | tail _ step reverse =>
    have back : AugmentedStep stock credit rank _ _ := ⟨step.2.1, step.1, step.2.2.symm⟩
    exact (Relation.ReflTransGen.single back).trans reverse

private theorem Exchange.card_eq {left right : Finset ℕ} (edge : Exchange left right) :
    left.card = right.card := by
  have leftCount := card_sdiff_add_card_inter left right
  have rightCount := card_sdiff_add_card_inter right left
  rw [edge.remove_one] at leftCount
  rw [edge.add_one, inter_comm right left] at rightCount
  exact leftCount.symm.trans rightCount

private theorem lift_real_path {stock left right : Finset ℕ} {credit : Bool} {rank : ℕ}
    (path : PoolPath stock left right) (valid : ValidBase stock credit rank ⟨left, false⟩) :
    AugmentedPath stock credit rank ⟨left, false⟩ ⟨right, false⟩ ∧
      ValidBase stock credit rank ⟨right, false⟩ := by
  induction path with
  | refl => exact ⟨.refl, valid⟩
  | @tail previous next _ step lifted =>
    obtain ⟨past, previousValid⟩ := lifted
    have prevCount : previous.card = rank := by simpa using previousValid.card_eq
    have nextValid : ValidBase stock credit rank ⟨next, false⟩ :=
      ⟨step.2.1, step.2.2.right_intervals, by simp, by simpa using step.2.2.card_eq.symm.trans prevCount⟩
    exact ⟨past.tail ⟨previousValid, nextValid, .real false step.2.2⟩, nextValid⟩

private theorem drop_credit {stock : Finset ℕ} {credit : Bool} {rank : ℕ} {base : AugmentedBase}
    (stockShape : TwoIntervals stock) (fits : rank ≤ stock.card) (valid : ValidBase stock credit rank base) :
    ∃ real, ValidBase stock credit rank ⟨real, false⟩ ∧ AugmentedPath stock credit rank base ⟨real, false⟩ := by
  obtain ⟨real, dummy⟩ := base
  cases dummy with
  | false => exact ⟨real, valid, .refl⟩
  | true =>
    have count : real.card + 1 = rank := valid.card_eq
    have proper : real ≠ stock := by
      intro equal
      rw [equal] at count
      omega
    obtain ⟨item, member, fresh, shape⟩ := extend_real stockShape valid.intervals valid.inside proper
    have sub : insert item real ⊆ stock := by
      intro index included
      rcases mem_insert.mp included with equal | old
      · simpa only [equal] using member
      · exact valid.inside old
    have next : ValidBase stock credit rank ⟨insert item real, false⟩ :=
      ⟨sub, shape, by simp, by simpa [card_insert_of_notMem fresh] using count⟩
    exact ⟨insert item real, next, Relation.ReflTransGen.single ⟨valid, next, .dropDummy fresh⟩⟩

private theorem forced_dummy {stock : Finset ℕ} {credit : Bool} {rank : ℕ} {base : AugmentedBase}
    (short : stock.card < rank) (valid : ValidBase stock credit rank base) : base = ⟨stock, true⟩ := by
  obtain ⟨real, dummy⟩ := base
  have upper : real.card ≤ stock.card := card_le_card valid.inside
  cases dummy with
  | false =>
    have count : real.card = rank := by simpa using valid.card_eq
    omega
  | true =>
    have count : real.card + 1 = rank := valid.card_eq
    have eq : real = stock := eq_of_subset_of_card_le valid.inside (by omega)
    rw [eq]

theorem connected_augmented {stock : Finset ℕ} {credit : Bool} {rank : ℕ} {left right : AugmentedBase}
    (stockShape : TwoIntervals stock) (leftValid : ValidBase stock credit rank left)
    (rightValid : ValidBase stock credit rank right) : AugmentedPath stock credit rank left right := by
  by_cases fits : rank ≤ stock.card
  · obtain ⟨leftReal, leftNormalized, leftPath⟩ := drop_credit stockShape fits leftValid
    obtain ⟨rightReal, rightNormalized, rightPath⟩ := drop_credit stockShape fits rightValid
    have leftCount : leftReal.card = rank := by simpa using leftNormalized.card_eq
    have rightCount : rightReal.card = rank := by simpa using rightNormalized.card_eq
    have middle := connected stockShape leftNormalized.inside rightNormalized.inside
      leftNormalized.intervals rightNormalized.intervals (leftCount.trans rightCount.symm)
    exact (leftPath.trans (lift_real_path middle leftNormalized).1).trans rightPath.reverse
  · rw [forced_dummy (by omega) leftValid, forced_dummy (by omega) rightValid]

theorem connected_of_pool_inclusion {small large : Finset ℕ} {smallCredit largeCredit : Bool}
    {rank : ℕ} {left right : AugmentedBase} (largeShape : TwoIntervals large)
    (stockInclusion : small ⊆ large) (creditInclusion : smallCredit = true → largeCredit = true)
    (leftValid : ValidBase small smallCredit rank left) (rightValid : ValidBase large largeCredit rank right) :
    AugmentedPath large largeCredit rank left right :=
  connected_augmented largeShape
    ⟨leftValid.inside.trans stockInclusion, leftValid.intervals,
      fun used => creditInclusion (leftValid.allowed used), leftValid.card_eq⟩ rightValid


end FairDivision.BF.Addendum.PoolExchangeConnectivity
