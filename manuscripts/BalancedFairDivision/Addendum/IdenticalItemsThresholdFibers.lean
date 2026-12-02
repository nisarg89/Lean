import BalancedFairDivision.Addendum.IdenticalItemsRankTwo
import BalancedFairDivision.Addendum.IdenticalItemsClassMixture
import Mathlib.Analysis.Convex.Topology
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Topology.Instances.Real.Lemmas

open scoped BigOperators

namespace BalancedFairDivision.Addendum.IdenticalItemsThresholdFibers

open IdenticalItemsRankTwo
open FairDivision.BF.Addendum.IdenticalItemsClassMixture

structure PairIntervals (Item : Type*) where
  lower : Item → Item → ℝ
  upper : Item → Item → ℝ
  valid : ∀ center other, other ≠ center → lower center other ≤ upper center other
  symmetric : ∀ left right, Set.Icc (lower left right) (upper left right) =
    Set.Icc (lower right left) (upper right left)
  adjacent : ∀ center left right, left ≠ center → right ≠ center → left ≠ right →
    (Set.Icc (lower center left) (upper center left) ∩
      Set.Icc (lower center right) (upper center right)).Nonempty

variable {Item : Type*}

namespace PairIntervals

def interval (data : PairIntervals Item) (left right : Item) : Set ℝ :=
  Set.Icc (data.lower left right) (data.upper left right)

def low (data : PairIntervals Item) (threshold : ℝ) : SimpleGraph Item where
  Adj left right := left ≠ right ∧ data.upper left right < threshold ∧
    data.upper right left < threshold
  symm := ⟨by intro _ _ h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def high (data : PairIntervals Item) (threshold : ℝ) : SimpleGraph Item where
  Adj left right := left ≠ right ∧ threshold < data.lower left right ∧
    threshold < data.lower right left
  symm := ⟨by intro _ _ h; exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def forbidden (data : PairIntervals Item) (threshold : ℝ) : SimpleGraph Item :=
  data.low threshold ⊔ data.high threshold

theorem low_high_disjoint (data : PairIntervals Item) (threshold : ℝ)
    {center left right : Item} (hLow : (data.low threshold).Adj center left)
    (hHigh : (data.high threshold).Adj center right) : False := by
  by_cases same : left = right
  · subst right
    exact (not_lt_of_ge (data.valid center left hLow.1.symm)) (hLow.2.1.trans hHigh.2.1)
  · obtain ⟨point, hleft, hright⟩ := data.adjacent center left right
      hLow.1.symm hHigh.1.symm same
    exact (not_lt_of_ge (hright.1.trans hleft.2)) (hLow.2.1.trans hHigh.2.1)

theorem forbidden_adj_iff (data : PairIntervals Item) (threshold : ℝ) {left right : Item} :
    (data.forbidden threshold).Adj left right ↔
      left ≠ right ∧ threshold ∉ data.interval left right := by
  change (data.low threshold).Adj left right ∨ (data.high threshold).Adj left right ↔ _
  constructor
  · rintro (hl | hh)
    · exact ⟨hl.1, fun hm => (not_lt_of_ge hm.2) hl.2.1⟩
    · exact ⟨hh.1, fun hm => (not_lt_of_ge hm.1) hh.2.1⟩
  · rintro ⟨hne, hn⟩
    have hupper : data.upper right left ∈ data.interval left right := by
      rw [interval, data.symmetric]
      exact ⟨data.valid right left hne, le_rfl⟩
    have hlower : data.lower right left ∈ data.interval left right := by
      rw [interval, data.symmetric]
      exact ⟨le_rfl, data.valid right left hne⟩
    by_cases hl : threshold < data.lower left right
    · exact Or.inr ⟨hne, hl, hl.trans_le hlower.1⟩
    · have hu : data.upper left right < threshold :=
        lt_of_not_ge fun hu => hn ⟨le_of_not_gt hl, hu⟩
      exact Or.inl ⟨hne, hu, hupper.2.trans_lt hu⟩

private theorem reachable_of_incident {first second : SimpleGraph Item}
    (disjoint : ∀ {center left right}, first.Adj center left → second.Adj center right → False)
    {start finish witness : Item} (hw : first.Adj start witness)
    (path : (first ⊔ second).Reachable start finish) : first.Reachable start finish := by
  have hp := (SimpleGraph.reachable_iff_reflTransGen _ _).1 path
  clear path
  suffices first.Reachable start finish ∧ ∃ neighbor, first.Adj finish neighbor from this.1
  induction hp with
  | refl => exact ⟨SimpleGraph.Reachable.rfl, witness, hw⟩
  | @tail previous next _ edge ih =>
    obtain ⟨reached, neighbor, hneighbor⟩ := ih
    change first.Adj previous next ∨ second.Adj previous next at edge
    rcases edge with he | he
    · exact ⟨reached.trans he.reachable, previous, he.symm⟩
    · exact (disjoint hneighbor he).elim

private theorem reachable_eq_of_isolated {graph : SimpleGraph Item} {start finish : Item}
    (isolated : ∀ neighbor, ¬graph.Adj start neighbor)
    (path : graph.Reachable start finish) : start = finish := by
  have hp := (SimpleGraph.reachable_iff_reflTransGen _ _).1 path
  clear path
  induction hp with
  | refl => rfl
  | @tail previous next _ edge ih =>
    rw [← ih] at edge
    exact (isolated next edge).elim

end PairIntervals

section Finite

variable [Fintype Item]

noncomputable def componentItems (graph : SimpleGraph Item) (start : Item) : Finset Item := by
  classical
  exact Finset.univ.filter (graph.Reachable start)

@[simp] theorem mem_componentItems {graph : SimpleGraph Item} {start item : Item} :
    item ∈ componentItems graph start ↔ graph.Reachable start item := by
  classical
  simp [componentItems]

def ComponentCapacity (graph : SimpleGraph Item) (weight : Item → ℝ) : Prop :=
  ∀ start, ∑ item ∈ componentItems graph start, weight item ≤ 1

def componentFiber (data : PairIntervals Item) (weight : Item → ℝ) : Set ℝ :=
  {threshold | ComponentCapacity (data.forbidden threshold) weight}

private theorem capacity_of_reachable_le {first second : SimpleGraph Item} {weight : Item → ℝ}
    (nonneg : ∀ item, 0 ≤ weight item) {start : Item}
    (included : ∀ item, first.Reachable start item → second.Reachable start item)
    (capacity : ComponentCapacity second weight) :
    ∑ item ∈ componentItems first start, weight item ≤ 1 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun item _ _ => nonneg item))
    (capacity start)
  intro item hm
  exact mem_componentItems.mpr (included item (mem_componentItems.mp hm))

theorem convex_componentFiber (data : PairIntervals Item) (weight : Item → ℝ)
    (nonneg : ∀ item, 0 ≤ weight item) (unit : ∀ item, weight item ≤ 1) :
    Convex ℝ (componentFiber data weight) := by
  classical
  apply convex_iff_ordConnected.mpr
  refine ⟨?_⟩
  intro lower hl upper hu threshold ht
  change ComponentCapacity (data.forbidden lower) weight at hl
  change ComponentCapacity (data.forbidden upper) weight at hu
  change ComponentCapacity (data.forbidden threshold) weight
  intro start
  by_cases hasLow : ∃ witness, (data.low threshold).Adj start witness
  · obtain ⟨witness, hw⟩ := hasLow
    refine capacity_of_reachable_le nonneg (fun item path => ?_) hu
    have hp := PairIntervals.reachable_of_incident (fun h₁ h₂ => data.low_high_disjoint threshold h₁ h₂) hw path
    have included : data.low threshold ≤ data.forbidden upper := by
      intro _ _ he
      exact Or.inl ⟨he.1, he.2.1.trans_le ht.2, he.2.2.trans_le ht.2⟩
    exact hp.mono included
  by_cases hasHigh : ∃ witness, (data.high threshold).Adj start witness
  · obtain ⟨witness, hw⟩ := hasHigh
    refine capacity_of_reachable_le nonneg (fun item path => ?_) hl
    have swapped : (data.high threshold ⊔ data.low threshold).Reachable start item := by
      rwa [sup_comm]
    have hp := PairIntervals.reachable_of_incident (fun h₁ h₂ => data.low_high_disjoint threshold h₂ h₁) hw swapped
    have included : data.high threshold ≤ data.forbidden lower := by
      intro _ _ he
      exact Or.inr ⟨he.1, ht.1.trans_lt he.2.1, ht.1.trans_lt he.2.2⟩
    exact hp.mono included
  have isolated : ∀ neighbor, ¬(data.forbidden threshold).Adj start neighbor := by
    intro neighbor he
    rcases he with he | he
    · exact hasLow ⟨neighbor, he⟩
    · exact hasHigh ⟨neighbor, he⟩
  have hs : componentItems (data.forbidden threshold) start = {start} := by
    ext item
    rw [mem_componentItems, Finset.mem_singleton]
    exact ⟨fun hp => (PairIntervals.reachable_eq_of_isolated isolated hp).symm,
      fun he => he ▸ SimpleGraph.Reachable.rfl⟩
  simpa [hs] using unit start

private def graphIntervals (data : PairIntervals Item) (graph : SimpleGraph Item) : Set ℝ :=
  ⋂ (left : Item) (right : Item) (_ : left ≠ right ∧ ¬graph.Adj left right),
    data.interval left right

omit [Fintype Item] in
private theorem mem_graphIntervals (data : PairIntervals Item) (graph : SimpleGraph Item)
    (threshold : ℝ) : threshold ∈ graphIntervals data graph ↔ data.forbidden threshold ≤ graph := by
  classical
  simp only [graphIntervals, Set.mem_iInter]
  constructor
  · intro hm left right he
    obtain ⟨hne, hn⟩ := (data.forbidden_adj_iff threshold).mp he
    by_contra h
    exact hn (hm left right ⟨hne, h⟩)
  · intro h left right hpair
    by_contra hn
    exact hpair.2 (h ((data.forbidden_adj_iff threshold).mpr ⟨hpair.1, hn⟩))

private theorem componentFiber_eq_iUnion (data : PairIntervals Item) (weight : Item → ℝ)
    (nonneg : ∀ item, 0 ≤ weight item) : componentFiber data weight =
      ⋃ graph : {graph : SimpleGraph Item // ComponentCapacity graph weight},
        graphIntervals data graph.val := by
  ext threshold
  simp only [Set.mem_iUnion, mem_graphIntervals, componentFiber, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨⟨data.forbidden threshold, h⟩, le_rfl⟩
  · rintro ⟨graph, hgraph⟩ start
    exact capacity_of_reachable_le nonneg (fun _ hp => hp.mono hgraph) graph.property

omit [Fintype Item] in
private theorem isClosed_graphIntervals (data : PairIntervals Item) (graph : SimpleGraph Item) :
    IsClosed (graphIntervals data graph) :=
  isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Icc

theorem isClosed_componentFiber (data : PairIntervals Item) (weight : Item → ℝ)
    (nonneg : ∀ item, 0 ≤ weight item) : IsClosed (componentFiber data weight) := by
  rw [componentFiber_eq_iUnion data weight nonneg]
  exact isClosed_iUnion_of_finite fun graph => isClosed_graphIntervals data graph.val

theorem isCompact_componentFiber (data : PairIntervals Item) (weight : Item → ℝ)
    (nonneg : ∀ item, 0 ≤ weight item) (total : ∑ item, weight item = 2) :
    IsCompact (componentFiber data weight) := by
  classical
  have inhabited : (Finset.univ : Finset Item).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at total
    norm_num at total
  obtain ⟨start, _⟩ := inhabited
  rw [componentFiber_eq_iUnion data weight nonneg]
  apply isCompact_iUnion
  intro graph
  have missing : ∃ other, ¬graph.val.Reachable start other := by
    by_contra! hall
    have hfull : componentItems graph.val start = Finset.univ := by
      ext item
      simp [hall item]
    have hcap := graph.property start
    rw [hfull, total] at hcap
    norm_num at hcap
  obtain ⟨other, hother⟩ := missing
  have hne : start ≠ other := fun he => hother (he ▸ SimpleGraph.Reachable.rfl)
  refine (isCompact_Icc (a := data.lower start other) (b := data.upper start other))
    |>.of_isClosed_subset (isClosed_graphIntervals data graph.val) ?_
  intro threshold hthreshold
  have included := (mem_graphIntervals data graph.val threshold).mp hthreshold
  by_contra hn
  exact hother (included ((data.forbidden_adj_iff threshold).mpr ⟨hne, hn⟩)).reachable

variable [DecidableEq Item]

def rankTwoBaseIndicators (matroid : Matroid Item) : Set (Item → ℝ) :=
  {vector | ∃ left right, left ≠ right ∧ matroid.IsBase {left, right} ∧
    pairIndicator (left, right) = vector}

def RankTwoFeasible (data : PairIntervals Item) (weight : Item → ℝ) (threshold : ℝ) : Prop :=
  ∃ matroid : Matroid Item, matroid.E = Set.univ ∧ matroid.eRank = 2 ∧
    weight ∈ convexHull ℝ (rankTwoBaseIndicators matroid) ∧
    ∀ left right, matroid.IsBase {left, right} → threshold ∈ data.interval left right

omit [Fintype Item] [DecidableEq Item] in
theorem isBase_pair_of_rankTwo {matroid : Matroid Item} (rank : matroid.eRank = 2)
    {base : Set Item} (hb : matroid.IsBase base) :
    ∃ left right, left ≠ right ∧ base = {left, right} :=
  Set.encard_eq_two.mp (hb.encard_eq_eRank.trans rank)

omit [DecidableEq Item] in
private theorem filteredSum_le_iff (weight : Item → ℝ) (predicate : Item → Prop)
    (first second : DecidablePred predicate) :
    (∑ item ∈ @Finset.filter Item predicate first Finset.univ, weight item) ≤ 1 ↔
    (∑ item ∈ @Finset.filter Item predicate second Finset.univ, weight item) ≤ 1 := by
  have same : @Finset.filter Item predicate first Finset.univ =
      @Finset.filter Item predicate second Finset.univ := by
    ext item
    simp only [Finset.mem_filter]
  rw [same]

private theorem rankTwoFeasible_of_classes {Class : Type*} [Finite Class] [DecidableEq Class]
    (data : PairIntervals Item) (weight : Item → ℝ) (threshold : ℝ) (classOf : Item → Class)
    (nonneg : ∀ item, 0 ≤ weight item) (total : ∑ item, weight item = 2)
    (capacity : ∀ label, classTotal classOf weight label ≤ 1)
    (allowed : ∀ left right, classOf left ≠ classOf right →
      threshold ∈ data.interval left right) : RankTwoFeasible data weight threshold := by
  let _ := Fintype.ofFinite Class
  obtain ⟨matroid, ground, rank, bases⟩ := exists_crossClass_matroid classOf weight total
    (fun label => by
      have hcap := capacity label
      unfold classTotal at hcap
      exact (filteredSum_le_iff weight (fun item => classOf item = label) _ _).mp hcap)
  refine ⟨matroid, ground, rank, ?_, ?_⟩
  · refine convexHull_mono ?_ (mem_convexHull_crossClassPairIndicators classOf weight nonneg capacity total)
    rintro _ ⟨⟨left, right⟩, hdiff, rfl⟩
    exact ⟨left, right, fun he => hdiff (congrArg classOf he),
      (bases _).mpr ⟨left, right, hdiff, rfl⟩, rfl⟩
  · intro left right hb
    obtain ⟨first, second, hdiff, he⟩ := (bases _).mp hb
    rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact allowed _ _ hdiff
    · exact allowed _ _ hdiff.symm

omit [Fintype Item] in
private theorem sum_pairIndicator (items : Finset Item) (left right : Item) :
    (∑ item ∈ items, pairIndicator (left, right) item) =
      (if left ∈ items then (1 : ℝ) else 0) + (if right ∈ items then 1 else 0) := by
  simp only [pairIndicator, Finset.sum_add_distrib, Finset.sum_ite_eq]

omit [Fintype Item] [DecidableEq Item] in
private theorem sum_le_of_mem_convexHull {vertices : Set (Item → ℝ)} {weight : Item → ℝ}
    {items : Finset Item} {bound : ℝ} (hw : weight ∈ convexHull ℝ vertices)
    (hb : ∀ vector ∈ vertices, ∑ item ∈ items, vector item ≤ bound) :
    ∑ item ∈ items, weight item ≤ bound := by
  let sumOn : (Item → ℝ) → ℝ := fun vector => ∑ item ∈ items, vector item
  have linear : IsLinearMap ℝ sumOn := by
    constructor
    · intros; simp [sumOn, Finset.sum_add_distrib]
    · intros; simp [sumOn, Finset.mul_sum, smul_eq_mul]
  exact convexHull_min (t := {vector | sumOn vector ≤ bound}) (fun _ h => hb _ h)
    (convex_halfSpace_le linear bound) hw

private theorem componentCapacity_of_rankTwoFeasible (data : PairIntervals Item)
    (weight : Item → ℝ) (threshold : ℝ) (positive : ∀ item, 0 < weight item)
    (feasible : RankTwoFeasible data weight threshold) :
    ComponentCapacity (data.forbidden threshold) weight := by
  classical
  obtain ⟨matroid, _, rank, hw, allowed⟩ := feasible
  have nonloop (item : Item) : matroid.IsNonloop item := by
    by_contra hn
    have hb : ∀ vector ∈ rankTwoBaseIndicators matroid,
        ∑ member ∈ ({item} : Finset Item), vector member ≤ 0 := by
      rintro _ ⟨left, right, _, hbase, rfl⟩
      have hl : left ≠ item := fun he => hn (hbase.indep.isNonloop_of_mem (by simp [he]))
      have hr : right ≠ item := fun he => hn (hbase.indep.isNonloop_of_mem (by simp [he]))
      simp [pairIndicator, hl, hr]
    exact (not_lt_of_ge (by simpa using sum_le_of_mem_convexHull hw hb)) (positive item)
  have sameAlong {left right : Item} (path : (data.forbidden threshold).Reachable left right) :
      matroid.closure {left} = matroid.closure {right} := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path with
    | refl => rfl
    | @tail previous next _ edge ih =>
      obtain ⟨hne, forbidden⟩ := (data.forbidden_adj_iff threshold).mp edge
      apply ih.trans
      apply ((nonloop previous).closure_eq_closure_iff_eq_or_dep (nonloop next)).mpr
      right
      intro hi
      apply forbidden
      apply allowed
      exact hi.isBase_of_eRk_ge (Set.toFinite _) (by
        rw [rank, hi.eRk_eq_encard, Set.encard_pair hne])
  intro start
  apply sum_le_of_mem_convexHull hw
  rintro _ ⟨left, right, hne, hbase, rfl⟩
  rw [sum_pairIndicator]
  by_cases hl : left ∈ componentItems (data.forbidden threshold) start
  · have hr : right ∉ componentItems (data.forbidden threshold) start := by
      intro hr
      have hp := sameAlong ((mem_componentItems.mp hl).symm.trans (mem_componentItems.mp hr))
      rcases ((nonloop left).closure_eq_closure_iff_eq_or_dep (nonloop right)).mp hp with he | hd
      · exact hne he
      · exact hd hbase.indep
    simp [hl, hr]
  · by_cases hr : right ∈ componentItems (data.forbidden threshold) start <;> simp [hl, hr]

theorem rankTwoFeasible_iff_componentCapacity (data : PairIntervals Item)
    (weight : Item → ℝ) (threshold : ℝ) (positive : ∀ item, 0 < weight item)
    (total : ∑ item, weight item = 2) : RankTwoFeasible data weight threshold ↔
    ComponentCapacity (data.forbidden threshold) weight := by
  classical
  refine ⟨componentCapacity_of_rankTwoFeasible data weight threshold positive, ?_⟩
  intro capacity
  let graph := data.forbidden threshold
  apply rankTwoFeasible_of_classes data weight threshold graph.connectedComponentMk
    (fun item => (positive item).le) total
  · intro label
    refine SimpleGraph.ConnectedComponent.ind (fun start => ?_) label
    have hs : (Finset.univ.filter (fun item =>
        graph.connectedComponentMk item = graph.connectedComponentMk start)) =
        componentItems graph start := by
      ext item
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_componentItems]
      exact SimpleGraph.ConnectedComponent.eq.trans SimpleGraph.reachable_comm
    simpa only [classTotal, hs] using capacity start
  · intro left right hdiff
    by_contra hn
    have hne : left ≠ right := fun he => hdiff (congrArg graph.connectedComponentMk he)
    exact hdiff (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ((data.forbidden_adj_iff threshold).mpr ⟨hne, hn⟩))

def rankTwoFiber (data : PairIntervals Item) (weight : Item → ℝ) : Set ℝ :=
  {threshold | RankTwoFeasible data weight threshold}

theorem rankTwoFiber_eq_componentFiber (data : PairIntervals Item) (weight : Item → ℝ)
    (positive : ∀ item, 0 < weight item) (total : ∑ item, weight item = 2) :
    rankTwoFiber data weight = componentFiber data weight := by
  ext threshold
  exact rankTwoFeasible_iff_componentCapacity data weight threshold positive total

theorem rankTwoFiber_nonempty (data : PairIntervals Item) (weight : Item → ℝ)
    (nonneg : ∀ item, 0 ≤ weight item) (unit : ∀ item, weight item ≤ 1)
    (total : ∑ item, weight item = 2) : (rankTwoFiber data weight).Nonempty := by
  classical
  obtain ⟨threshold, point, _, capacity, allowed⟩ := exists_threshold_classes weight nonneg unit total
    data.lower data.upper data.valid data.symmetric data.adjacent
  refine ⟨threshold, rankTwoFeasible_of_classes data weight threshold (medianClass point threshold)
    nonneg total ?_ allowed⟩
  intro label
  unfold classTotal
  exact (filteredSum_le_iff weight (fun item => medianClass point threshold item = label) _ _).mp
    (capacity label)

theorem convex_rankTwoFiber (data : PairIntervals Item) (weight : Item → ℝ)
    (positive : ∀ item, 0 < weight item) (unit : ∀ item, weight item ≤ 1)
    (total : ∑ item, weight item = 2) : Convex ℝ (rankTwoFiber data weight) := by
  rw [rankTwoFiber_eq_componentFiber data weight positive total]
  exact convex_componentFiber data weight (fun item => (positive item).le) unit

theorem isClosed_rankTwoFiber (data : PairIntervals Item) (weight : Item → ℝ)
    (positive : ∀ item, 0 < weight item) (total : ∑ item, weight item = 2) :
    IsClosed (rankTwoFiber data weight) := by
  rw [rankTwoFiber_eq_componentFiber data weight positive total]
  exact isClosed_componentFiber data weight fun item => (positive item).le

theorem rankTwoFiber_eq_Icc (data : PairIntervals Item) (weight : Item → ℝ)
    (positive : ∀ item, 0 < weight item) (unit : ∀ item, weight item ≤ 1)
    (total : ∑ item, weight item = 2) :
    ∃ lower upper : ℝ, lower ≤ upper ∧ rankTwoFiber data weight = Set.Icc lower upper := by
  have nonneg := fun item => (positive item).le
  have inhabited := rankTwoFiber_nonempty data weight nonneg unit total
  have connected : IsConnected (rankTwoFiber data weight) :=
    ⟨inhabited, isPreconnected_iff_ordConnected.mpr (convex_rankTwoFiber data weight positive unit total).ordConnected⟩
  have compact : IsCompact (rankTwoFiber data weight) := by
    rw [rankTwoFiber_eq_componentFiber data weight positive total]
    exact isCompact_componentFiber data weight nonneg total
  have he := eq_Icc_of_connected_compact connected compact
  refine ⟨_, _, ?_, he⟩
  rwa [he, Set.nonempty_Icc] at inhabited

end Finite


end BalancedFairDivision.Addendum.IdenticalItemsThresholdFibers
