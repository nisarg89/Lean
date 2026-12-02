import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Topology.Instances.Real.Lemmas
import BalancedFairDivision.Addendum.IdenticalItemsThresholdFibers

open scoped BigOperators ENat
open Matroid

namespace BalancedFairDivision.Addendum.IdenticalItemsSmallRank

variable {Item : Type*}

theorem finite_Icc_helly [Fintype Item] [Nonempty Item] (lower upper : Item → ℝ)
    (overlap : ∀ left right, (Set.Icc (lower left) (upper left) ∩
      Set.Icc (lower right) (upper right)).Nonempty) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ (⋂ item, Set.Icc (lower item) (upper item)) = Set.Icc lo hi := by
  classical
  obtain ⟨left, _, hleft⟩ := Finset.exists_max_image Finset.univ lower Finset.univ_nonempty
  obtain ⟨right, _, hright⟩ := Finset.exists_min_image Finset.univ upper Finset.univ_nonempty
  obtain ⟨point, hpoint⟩ := overlap left right
  refine ⟨lower left, upper right, hpoint.1.1.trans hpoint.2.2, ?_⟩
  ext point
  simp only [Set.mem_iInter, Set.mem_Icc]
  exact ⟨fun hp => ⟨(hp left).1, (hp right).2⟩, fun hp item =>
    ⟨(hleft item (Finset.mem_univ _)).trans hp.1, hp.2.trans (hright item (Finset.mem_univ _))⟩⟩

noncomputable def basisIndicator (base : Set Item) (item : Item) : ℝ :=
  @ite ℝ (item ∈ base) (Classical.propDecidable _) 1 0

def basisIndicators (matroid : Matroid Item) : Set (Item → ℝ) :=
  {vector | ∃ base, matroid.IsBase base ∧ basisIndicator base = vector}

def basisPolytope (matroid : Matroid Item) : Set (Item → ℝ) :=
  convexHull ℝ (basisIndicators matroid)

def complementWeights (vector : Item → ℝ) : Item → ℝ := fun item => 1 - vector item

private noncomputable def complementAffine : (Item → ℝ) →ᵃ[ℝ] (Item → ℝ) :=
  AffineMap.const ℝ (Item → ℝ) (fun _ : Item => (1 : ℝ)) - AffineMap.id ℝ (Item → ℝ)

private theorem complementAffine_apply (vector : Item → ℝ) :
    complementAffine vector = complementWeights vector := rfl

theorem basisIndicator_compl (base : Set Item) :
    basisIndicator baseᶜ = complementWeights (basisIndicator base) := by
  classical
  funext item
  by_cases hi : item ∈ base <;> simp [basisIndicator, complementWeights, hi]

theorem dual_isBase_compl_iff {matroid : Matroid Item} (ground : matroid.E = Set.univ)
    (base : Set Item) : matroid✶.IsBase baseᶜ ↔ matroid.IsBase base := by
  have same : Set.univ \ baseᶜ = base := by ext item; simp
  rw [Matroid.dual_isBase_iff (by simp [ground]), ground, same]

private theorem basisIndicators_dual {matroid : Matroid Item} (ground : matroid.E = Set.univ) :
    basisIndicators matroid✶ = complementAffine '' basisIndicators matroid := by
  ext vector
  constructor
  · rintro ⟨base, hb, rfl⟩
    refine ⟨basisIndicator baseᶜ, ⟨baseᶜ, ?_, rfl⟩, ?_⟩
    · apply (dual_isBase_compl_iff ground baseᶜ).mp
      simpa only [compl_compl] using hb
    · rw [complementAffine_apply, ← basisIndicator_compl, compl_compl]
  · rintro ⟨_, ⟨base, hb, rfl⟩, rfl⟩
    exact ⟨baseᶜ, (dual_isBase_compl_iff ground base).mpr hb,
      (basisIndicator_compl base).trans (complementAffine_apply _).symm⟩

theorem mem_basisPolytope_dual_iff {matroid : Matroid Item} (ground : matroid.E = Set.univ)
    (weight : Item → ℝ) :
    complementWeights weight ∈ basisPolytope matroid✶ ↔ weight ∈ basisPolytope matroid := by
  rw [basisPolytope, basisIndicators_dual ground, ← AffineMap.image_convexHull]
  have involution (vector : Item → ℝ) : complementWeights (complementWeights vector) = vector := by
    funext item
    simp [complementWeights]
  constructor
  · rintro ⟨vector, hv, he⟩
    have same : vector = weight := by
      simpa only [complementAffine_apply, involution] using congrArg complementWeights he
    exact same ▸ hv
  · exact fun hw => ⟨weight, hw, complementAffine_apply weight⟩

def ThresholdFeasible (rank : ℕ) (interval : Set Item → Set ℝ)
    (weight : Item → ℝ) (threshold : ℝ) : Prop :=
  ∃ matroid : Matroid Item, matroid.E = Set.univ ∧ matroid.eRank = rank ∧
    weight ∈ basisPolytope matroid ∧
    ∀ base, matroid.IsBase base → threshold ∈ interval base

def thresholdFiber (rank : ℕ) (interval : Set Item → Set ℝ) (weight : Item → ℝ) : Set ℝ :=
  {threshold | ThresholdFeasible rank interval weight threshold}

theorem thresholdFiber_zero (interval : Set Item → Set ℝ) :
    thresholdFiber 0 interval (0 : Item → ℝ) = interval ∅ := by
  ext threshold
  change ThresholdFeasible 0 interval 0 threshold ↔ _
  constructor
  · rintro ⟨matroid, ground, rank, _, allowed⟩
    have same := (Matroid.eq_loopyOn_iff_eRank (M := matroid) (X := Set.univ)).mpr
      ⟨by simpa using rank, ground⟩
    exact allowed ∅ (same.symm ▸ Matroid.loopyOn_isBase_iff.mpr rfl)
  · intro allowed
    refine ⟨Matroid.loopyOn Set.univ, rfl, by simp, subset_convexHull ℝ _ ?_, ?_⟩
    · exact ⟨∅, Matroid.loopyOn_isBase_iff.mpr rfl, by funext item; simp [basisIndicator]⟩
    · intro base hb
      simpa only [Matroid.loopyOn_isBase_iff.mp hb] using allowed

private theorem singletonBase_matroid [Finite Item] [Nonempty Item] :
    ∃ matroid : Matroid Item, matroid.E = Set.univ ∧ matroid.eRank = 1 ∧
      ∀ base, matroid.IsBase base ↔ ∃ item : Item, base = {item} := by
  classical
  let singleton : Set Item → Prop := fun base => ∃ item : Item, base = {item}
  let chosen := Classical.choice (inferInstance : Nonempty Item)
  have existsBase : ∃ base, singleton base := ⟨{chosen}, chosen, rfl⟩
  have exchange : Matroid.ExchangeProperty singleton := by
    rintro _ _ ⟨first, rfl⟩ ⟨second, rfl⟩ removed ⟨hmem, hout⟩
    have same : removed = first := by simpa using hmem
    subst removed
    refine ⟨second, ⟨by simp, ?_⟩, second, by simp⟩
    intro hsecond
    exact hout (by simpa using (Set.mem_singleton_iff.mp hsecond).symm)
  let matroid := Matroid.ofIsBaseOfFinite Set.finite_univ singleton existsBase exchange
    (fun _ _ => Set.subset_univ _)
  have hb : matroid.IsBase {chosen} := ⟨chosen, rfl⟩
  exact ⟨matroid, rfl, by simpa using hb.encard_eq_eRank.symm, fun _ => Iff.rfl⟩

theorem thresholdFeasible_one_iff [Fintype Item] (interval : Set Item → Set ℝ)
    (weight : Item → ℝ) (threshold : ℝ) (positive : ∀ item, 0 < weight item)
    (total : ∑ item, weight item = 1) :
    ThresholdFeasible 1 interval weight threshold ↔ ∀ item, threshold ∈ interval {item} := by
  classical
  constructor
  · rintro ⟨matroid, _, rank, hw, allowed⟩ item
    apply allowed
    by_contra hn
    obtain ⟨indices, _, coeff, vertex, _, _, vertices, combo⟩ :=
      mem_convexHull_iff_exists_fintype.mp hw
    have zero (index : indices) : vertex index item = 0 := by
      obtain ⟨base, hb, same⟩ := vertices index
      rw [← same]
      obtain ⟨member, rfl⟩ := Set.encard_eq_one.mp
        (hb.encard_eq_eRank.trans (by simpa using rank))
      have distinct : item ≠ member := fun he => hn (he ▸ hb)
      simp [basisIndicator, distinct]
    have atItem := congrFun combo item
    simp only [Finset.sum_apply, Pi.smul_apply, zero, smul_zero, Finset.sum_const_zero] at atItem
    exact (positive item).ne' atItem.symm
  · intro allowed
    have : Nonempty Item := by
      by_contra! empty
      simp at total
    obtain ⟨matroid, ground, rank, bases⟩ := singletonBase_matroid (Item := Item)
    refine ⟨matroid, ground, by simpa using rank, ?_, ?_⟩
    · apply mem_convexHull_of_exists_fintype weight (fun item => basisIndicator {item})
        (fun item => (positive item).le) total
      · exact fun item => ⟨{item}, (bases _).mpr ⟨item, rfl⟩, rfl⟩
      · funext item
        simp [basisIndicator]
    · intro base hb
      obtain ⟨item, rfl⟩ := (bases base).mp hb
      exact allowed item

structure RankIntervals (Item : Type*) (rank : ℕ) where
  lower : Set Item → ℝ
  upper : Set Item → ℝ
  valid : ∀ base : Set Item, base.encard = (rank : ℕ∞) → lower base ≤ upper base
  adjacent : ∀ first second : Set Item, first.encard = (rank : ℕ∞) → second.encard = (rank : ℕ∞) →
    (first \ second).encard = 1 → (second \ first).encard = 1 →
    (Set.Icc (lower first) (upper first) ∩ Set.Icc (lower second) (upper second)).Nonempty

def RankIntervals.interval {rank : ℕ} (data : RankIntervals Item rank) (base : Set Item) : Set ℝ :=
  Set.Icc (data.lower base) (data.upper base)

private theorem compl_sdiff_swap (first second : Set Item) : firstᶜ \ secondᶜ = second \ first := by
  ext item
  simp [and_comm]

section Finite

variable [Fintype Item]

private theorem encard_compl_of_add {rank corank : ℕ} (size : rank + corank = Fintype.card Item)
    {base : Set Item} (hb : base.encard = rank) : baseᶜ.encard = corank := by
  have h := Set.encard_add_encard_compl base
  rw [hb, ENat.card_eq_coe_fintype_card, ← size, Nat.cast_add] at h
  exact ENat.add_right_injective_of_ne_top (by simp) h

def RankIntervals.compl {rank corank : ℕ} (data : RankIntervals Item rank)
    (size : rank + corank = Fintype.card Item) : RankIntervals Item corank where
  lower base := data.lower baseᶜ
  upper base := data.upper baseᶜ
  valid base hb := data.valid _ (encard_compl_of_add (by omega : corank + rank = _) hb)
  adjacent first second hf hs hfs hsf := by
    apply data.adjacent
    · exact encard_compl_of_add (by omega : corank + rank = _) hf
    · exact encard_compl_of_add (by omega : corank + rank = _) hs
    · rwa [compl_sdiff_swap]
    · rwa [compl_sdiff_swap]

private theorem thresholdFeasible_compl {rank corank : ℕ}
    (size : rank + corank = Fintype.card Item) {interval : Set Item → Set ℝ}
    {weight : Item → ℝ} {threshold : ℝ} (h : ThresholdFeasible rank interval weight threshold) :
    ThresholdFeasible corank (fun base => interval baseᶜ) (complementWeights weight) threshold := by
  obtain ⟨matroid, ground, hrank, hw, allowed⟩ := h
  refine ⟨matroid✶, by simpa using ground, ?_, (mem_basisPolytope_dual_iff ground weight).mpr hw, ?_⟩
  · obtain ⟨base, hb⟩ := matroid.exists_isBase
    rw [← ((dual_isBase_compl_iff ground base).mpr hb).encard_eq_eRank]
    exact encard_compl_of_add size (hb.encard_eq_eRank.trans hrank)
  · intro base hb
    apply allowed
    apply (dual_isBase_compl_iff ground baseᶜ).mp
    simpa only [compl_compl] using hb

theorem thresholdFiber_dual {rank corank : ℕ} (size : rank + corank = Fintype.card Item)
    (interval : Set Item → Set ℝ) (weight : Item → ℝ) :
    thresholdFiber rank interval weight =
      thresholdFiber corank (fun base => interval baseᶜ) (complementWeights weight) := by
  ext threshold
  change ThresholdFeasible rank interval weight threshold ↔ _
  refine ⟨thresholdFeasible_compl size, fun h => ?_⟩
  have hback := thresholdFeasible_compl (by omega : corank + rank = Fintype.card Item) h
  have same : complementWeights (complementWeights weight) = weight := by
    funext item
    simp [complementWeights]
  simpa only [compl_compl, same] using hback

omit [Fintype Item] in
private theorem singleton_sdiff_singleton {left right : Item} (hne : left ≠ right) :
    ({left} : Set Item) \ {right} = {left} := by
  ext item
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨And.left, fun h => ⟨h, fun hr => hne (h.symm.trans hr)⟩⟩

theorem thresholdFiber_one_eq_Icc (data : RankIntervals Item 1) (weight : Item → ℝ)
    (positive : ∀ item, 0 < weight item) (total : ∑ item, weight item = 1) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ thresholdFiber 1 data.interval weight = Set.Icc lo hi := by
  classical
  have : Nonempty Item := by
    by_contra! empty
    simp at total
  have same : thresholdFiber 1 data.interval weight = ⋂ item, data.interval {item} := by
    ext threshold
    exact (thresholdFeasible_one_iff _ _ _ positive total).trans Set.mem_iInter.symm
  rw [same]
  apply finite_Icc_helly (fun item => data.lower {item}) (fun item => data.upper {item})
  intro left right
  by_cases h : left = right
  · subst right
    simpa only [Set.inter_self, Set.nonempty_Icc] using data.valid {left} (by simp)
  · apply data.adjacent {left} {right} (by simp) (by simp)
    · simp [singleton_sdiff_singleton h]
    · simp [singleton_sdiff_singleton (Ne.symm h)]

open IdenticalItemsThresholdFibers
open FairDivision.BF.Addendum.IdenticalItemsClassMixture (pairIndicator)

omit [Fintype Item] in
private theorem pair_sdiff_pair {center left right : Item} (hl : left ≠ center)
  (_hr : right ≠ center) (hne : left ≠ right) :
    ({center, left} : Set Item) \ {center, right} = {left} := by
  ext item
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

def RankIntervals.toPairIntervals (data : RankIntervals Item 2) : PairIntervals Item where
  lower left right := data.lower {left, right}
  upper left right := data.upper {left, right}
  valid center other h := data.valid _ (Set.encard_pair (Ne.symm h))
  symmetric left right := by rw [Set.pair_comm left right]
  adjacent center left right hl hr hne := by
    apply data.adjacent _ _ (Set.encard_pair (Ne.symm hl)) (Set.encard_pair (Ne.symm hr))
    · simp [pair_sdiff_pair hl hr hne]
    · simp [pair_sdiff_pair hr hl (Ne.symm hne)]

theorem star_eq_Icc (data : RankIntervals Item 2) (center : Item)
    (hasOther : ∃ other, other ≠ center) :
    ∃ lo hi : ℝ, lo ≤ hi ∧
      (⋂ other : {item : Item // item ≠ center}, data.interval {center, other.val}) = Set.Icc lo hi := by
  classical
  have : Nonempty {item : Item // item ≠ center} := by
    obtain ⟨other, hother⟩ := hasOther
    exact ⟨⟨other, hother⟩⟩
  apply finite_Icc_helly (fun other : {item : Item // item ≠ center} => data.lower {center, other.val})
    (fun other => data.upper {center, other.val})
  intro left right
  by_cases h : left.val = right.val
  · simpa only [← h, Set.inter_self, Set.nonempty_Icc] using
      data.valid {center, left.val} (Set.encard_pair (Ne.symm left.property))
  · exact data.toPairIntervals.adjacent center left.val right.val left.property right.property h

variable [DecidableEq Item]

omit [Fintype Item] in
private theorem basisIndicator_pair {left right : Item} (hne : left ≠ right) :
    basisIndicator {left, right} = pairIndicator (left, right) := by
  classical
  funext item
  by_cases hl : item = left
  · subst item
    simp [basisIndicator, pairIndicator, Ne.symm hne]
  · by_cases hr : item = right
    · subst item
      simp [basisIndicator, pairIndicator, hne]
    · simp [basisIndicator, pairIndicator, hl, hr, Ne.symm hl, Ne.symm hr]

omit [Fintype Item] in
private theorem basisIndicators_eq_rankTwo {matroid : Matroid Item} (rank : matroid.eRank = 2) :
    basisIndicators matroid = rankTwoBaseIndicators matroid := by
  ext vector
  constructor
  · rintro ⟨base, hb, rfl⟩
    obtain ⟨left, right, hne, rfl⟩ := isBase_pair_of_rankTwo rank hb
    exact ⟨left, right, hne, hb, (basisIndicator_pair hne).symm⟩
  · rintro ⟨left, right, hne, hb, rfl⟩
    exact ⟨{left, right}, hb, basisIndicator_pair hne⟩

omit [Fintype Item] in
theorem thresholdFiber_two_eq_rankTwoFiber (data : RankIntervals Item 2) (weight : Item → ℝ) :
    thresholdFiber 2 data.interval weight = rankTwoFiber data.toPairIntervals weight := by
  ext threshold
  change ThresholdFeasible 2 data.interval weight threshold ↔
    RankTwoFeasible data.toPairIntervals weight threshold
  constructor
  · rintro ⟨matroid, ground, rank, hw, allowed⟩
    have hr : matroid.eRank = 2 := by simpa using rank
    refine ⟨matroid, ground, hr, ?_, fun left right hb => allowed {left, right} hb⟩
    simpa only [basisPolytope, basisIndicators_eq_rankTwo hr] using hw
  · rintro ⟨matroid, ground, rank, hw, allowed⟩
    refine ⟨matroid, ground, by simpa using rank, ?_, ?_⟩
    · simpa only [basisPolytope, basisIndicators_eq_rankTwo rank] using hw
    · intro base hb
      obtain ⟨left, right, _, rfl⟩ := isBase_pair_of_rankTwo rank hb
      exact allowed left right hb

theorem thresholdFeasible_two_iff_componentCapacity (data : RankIntervals Item 2)
    (weight : Item → ℝ) (threshold : ℝ) (positive : ∀ item, 0 < weight item)
    (total : ∑ item, weight item = 2) : ThresholdFeasible 2 data.interval weight threshold ↔
    ComponentCapacity (data.toPairIntervals.forbidden threshold) weight := by
  change threshold ∈ thresholdFiber 2 data.interval weight ↔ _
  rw [thresholdFiber_two_eq_rankTwoFiber]
  exact rankTwoFeasible_iff_componentCapacity data.toPairIntervals weight threshold positive total

private theorem thresholdFiber_eq_Icc_of_rank_le_two {rank : ℕ} (hpos : 0 < rank) (hle : rank ≤ 2)
    (data : RankIntervals Item rank) (weight : Item → ℝ) (positive : ∀ item, 0 < weight item)
    (unit : ∀ item, weight item ≤ 1) (total : ∑ item, weight item = rank) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ thresholdFiber rank data.interval weight = Set.Icc lo hi := by
  have cases : rank = 1 ∨ rank = 2 := by omega
  rcases cases with rfl | rfl
  · exact thresholdFiber_one_eq_Icc data weight positive (by simpa using total)
  · rw [thresholdFiber_two_eq_rankTwoFiber]
    exact rankTwoFiber_eq_Icc data.toPairIntervals weight positive unit (by simpa using total)

theorem thresholdFiber_eq_Icc_of_min_rank_corank_le_two {rank : ℕ}
    (hpos : 0 < rank) (hlt : rank < Fintype.card Item)
    (small : min rank (Fintype.card Item - rank) ≤ 2)
    (data : RankIntervals Item rank) (weight : Item → ℝ)
    (positive : ∀ item, 0 < weight item) (strictUnit : ∀ item, weight item < 1)
    (total : ∑ item, weight item = rank) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ thresholdFiber rank data.interval weight = Set.Icc lo hi := by
  by_cases smallRank : rank ≤ 2
  · exact thresholdFiber_eq_Icc_of_rank_le_two hpos smallRank data weight positive
      (fun item => (strictUnit item).le) total
  · let corank := Fintype.card Item - rank
    have size : rank + corank = Fintype.card Item := by dsimp [corank]; omega
    have smallCorank : corank ≤ 2 := by dsimp [corank]; omega
    have posCorank : 0 < corank := by dsimp [corank]; omega
    have dualTotal : ∑ item, complementWeights weight item = corank := by
      simp only [complementWeights, Finset.sum_sub_distrib, total, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hlt.le]
    rw [thresholdFiber_dual size]
    exact thresholdFiber_eq_Icc_of_rank_le_two posCorank smallCorank (data.compl size)
      (complementWeights weight) (fun item => sub_pos.mpr (strictUnit item))
      (fun item => sub_le_self _ (positive item).le) dualTotal

end Finite


end BalancedFairDivision.Addendum.IdenticalItemsSmallRank
