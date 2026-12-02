import BalancedFairDivision.Addendum.IdenticalItemsRounding
import BalancedFairDivision.Addendum.IdenticalItemsSmallRank
import BalancedFairDivision.Addendum.IdenticalItemsThresholdLimit

/-! Finite rounding and threshold-fiber lemmas for identical-item allocations. -/

set_option autoImplicit false

open scoped BigOperators ENat
open Matroid

namespace FairDivision.BF.Addendum.IdenticalItemsExistence

open IdenticalItemsMatroidUnion
open IdenticalItemsRounding
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank
open IdenticalItemsThresholdLimit

/-- A fixed-one face followed by a fixed-zero face is represented by
contraction followed by deletion. -/
theorem contractDelete_isBase_iff
  {Item : Type*} {matroid : Matroid Item} {core deleted base : Set Item}
  (coreIndependent : matroid.Indep core)
  (deletedCoindependent : (matroid ／ core).Coindep deleted) :
  ((matroid ／ core) ＼ deleted).IsBase base ↔
    matroid.IsBase (base ∪ core) ∧ Disjoint base core ∧ Disjoint base deleted := by
  rw [deletedCoindependent.delete_isBase_iff, coreIndependent.contract_isBase_iff]
  constructor
  · rintro ⟨⟨hbase, hcore⟩, hdeleted⟩
    exact ⟨hbase, hcore, hdeleted⟩
  · rintro ⟨hbase, hcore, hdeleted⟩
    exact ⟨⟨hbase, hcore⟩, hdeleted⟩

/-- Indicators add across disjoint fixed-one and residual coordinates. -/
theorem basisIndicator_union_of_disjoint
  {Item : Type*} [DecidableEq Item] {core base : Set Item}
  (disjoint : Disjoint core base) :
  basisIndicator (core ∪ base) =
    basisIndicator core + basisIndicator base := by
  classical
  funext item
  by_cases hcore : item ∈ core <;> by_cases hbase : item ∈ base
  · exact (disjoint.le_bot ⟨hcore, hbase⟩).elim
  · simp [basisIndicator, hcore, hbase]
  · simp [basisIndicator, hcore, hbase]
  · simp [basisIndicator, hcore, hbase]

/-- A basis-polytope point fixed to one on a core and zero on a deleted set
has a supporting basis in the corresponding contraction-deletion face. -/
theorem exists_contractDelete_base_of_fixed_coordinates
  {Item : Type*} [Fintype Item] {matroid : Matroid Item}
  {core deleted : Set Item} (coreIndependent : matroid.Indep core)
  (deletedCoindependent : (matroid ／ core).Coindep deleted)
  (weight : Item → ℝ) (weightInPolytope : weight ∈ basisPolytope matroid)
  (oneOnCore : ∀ item ∈ core, weight item = 1)
  (zeroOnDeleted : ∀ item ∈ deleted, weight item = 0) :
  ∃ base, ((matroid ／ core) ＼ deleted).IsBase (Set.diff base core) ∧
    matroid.IsBase base ∧ core ⊆ base ∧ Disjoint base deleted := by
  classical
  obtain ⟨indices, _, coeff, vertex, coeffNonneg, coeffSum, vertices, combo⟩ :=
    mem_convexHull_iff_exists_fintype.mp weightInPolytope
  have existsPositive : ∃ index : indices, 0 < coeff index := by
    by_contra noPositive
    have coeffZero (index : indices) : coeff index = 0 := by
      apply le_antisymm
      · exact le_of_not_gt (fun positive => noPositive ⟨index, positive⟩)
      · exact coeffNonneg index
    have sumZero : (∑ index, coeff index) = 0 := by simp [coeffZero]
    rw [coeffSum] at sumZero
    norm_num at sumZero
  obtain ⟨chosen, chosenPositive⟩ := existsPositive
  obtain ⟨base, baseIsBase, vertex_eq⟩ := vertices chosen
  have coordinate (item : Item) :
      (∑ index, coeff index * vertex index item) = weight item := by
    have h := congrFun combo item
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have vertex_le_one (index : indices) (item : Item) : vertex index item ≤ 1 := by
    obtain ⟨basis, _, same⟩ := vertices index
    rw [← same]
    by_cases hmem : item ∈ basis <;> simp [basisIndicator, hmem]
  have vertex_nonneg (index : indices) (item : Item) : 0 ≤ vertex index item := by
    obtain ⟨basis, _, same⟩ := vertices index
    rw [← same]
    by_cases hmem : item ∈ basis <;> simp [basisIndicator, hmem]
  have vertex_one (item : Item) (hitem : item ∈ core) : vertex chosen item = 1 := by
    have deficitSum : (∑ index, coeff index * (1 - vertex index item)) = 0 := by
      calc
        _ = ∑ index, (coeff index - coeff index * vertex index item) := by
          apply Finset.sum_congr rfl
          intro index _
          ring
        _ = (∑ index, coeff index) - ∑ index, coeff index * vertex index item := by
          rw [Finset.sum_sub_distrib]
        _ = 0 := by rw [coeffSum, coordinate, oneOnCore item hitem]; norm_num
    have termNonneg (index : indices) :
        0 ≤ coeff index * (1 - vertex index item) :=
      mul_nonneg (coeffNonneg index) (sub_nonneg.mpr (vertex_le_one index item))
    have chosenLe := Finset.single_le_sum (fun index _ => termNonneg index)
      (Finset.mem_univ chosen)
    rw [deficitSum] at chosenLe
    have termZero : coeff chosen * (1 - vertex chosen item) = 0 :=
      le_antisymm chosenLe (termNonneg chosen)
    rcases mul_eq_zero.mp termZero with coeffZero | valueZero
    · exact (ne_of_gt chosenPositive coeffZero).elim
    · linarith
  have vertex_zero (item : Item) (hitem : item ∈ deleted) : vertex chosen item = 0 := by
    have termNonneg (index : indices) : 0 ≤ coeff index * vertex index item :=
      mul_nonneg (coeffNonneg index) (vertex_nonneg index item)
    have chosenLe := Finset.single_le_sum (fun index _ => termNonneg index)
      (Finset.mem_univ chosen)
    rw [coordinate, zeroOnDeleted item hitem] at chosenLe
    have termZero : coeff chosen * vertex chosen item = 0 :=
      le_antisymm chosenLe (termNonneg chosen)
    rcases mul_eq_zero.mp termZero with coeffZero | valueZero
    · exact (ne_of_gt chosenPositive coeffZero).elim
    · exact valueZero
  have coreSubset : core ⊆ base := by
    intro item hitem
    have hvalue : basisIndicator base item = 1 := by
      rw [vertex_eq]
      exact vertex_one item hitem
    by_contra notMem
    simp [basisIndicator, notMem] at hvalue
  have baseDeleted : Disjoint base deleted := Set.disjoint_left.mpr fun item hbase hdeleted => by
    have hvalue : basisIndicator base item = 0 := by
      rw [vertex_eq]
      exact vertex_zero item hdeleted
    simp [basisIndicator, hbase] at hvalue
  have residualUnion : Set.diff base core ∪ core = base := by
    ext item
    change ((item ∈ base ∧ item ∉ core) ∨ item ∈ core) ↔ item ∈ base
    constructor
    · rintro (⟨hbase, _⟩ | hcore)
      · exact hbase
      · exact coreSubset hcore
    · intro hbase
      by_cases hcore : item ∈ core
      · exact Or.inr hcore
      · exact Or.inl ⟨hbase, hcore⟩
  have residualCore : Disjoint (Set.diff base core) core :=
    Set.disjoint_left.mpr fun item hresidual hcore => hresidual.2 hcore
  have residualDeleted : Disjoint (Set.diff base core) deleted :=
    Set.disjoint_left.mpr fun item hresidual hdeleted =>
      (Set.disjoint_left.mp baseDeleted) hresidual.1 hdeleted
  have minorBase : ((matroid ／ core) ＼ deleted).IsBase (Set.diff base core) :=
    (contractDelete_isBase_iff coreIndependent deletedCoindependent).2
      ⟨by rw [residualUnion]; exact baseIsBase, residualCore, residualDeleted⟩
  exact ⟨base, minorBase, baseIsBase, coreSubset, baseDeleted⟩

/-- Removing fixed-one and fixed-zero coordinates from a basis-polytope point
leaves a point in the basis polytope of the corresponding minor. -/
theorem basisPolytope_contractDelete_face
  {Item : Type*} [Fintype Item] {matroid : Matroid Item}
  {core deleted : Set Item} (coreIndependent : matroid.Indep core)
  (deletedCoindependent : (matroid ／ core).Coindep deleted)
  (weight : Item → ℝ) (weightInPolytope : weight ∈ basisPolytope matroid)
  (oneOnCore : ∀ item ∈ core, weight item = 1)
  (zeroOnDeleted : ∀ item ∈ deleted, weight item = 0) :
  (fun item => weight item - basisIndicator core item) ∈
    basisPolytope ((matroid ／ core) ＼ deleted) := by
  classical
  obtain ⟨indices, _, coeff, vertex, coeffNonneg, coeffSum, vertices, combo⟩ :=
    mem_convexHull_iff_exists_fintype.mp weightInPolytope
  obtain ⟨chosenBase, chosenMinorBase, _, _, _⟩ :=
    exists_contractDelete_base_of_fixed_coordinates coreIndependent
      deletedCoindependent weight weightInPolytope oneOnCore zeroOnDeleted
  let originalBase (index : indices) : Set Item := Classical.choose (vertices index)
  have originalBaseIsBase (index : indices) : matroid.IsBase (originalBase index) :=
    (Classical.choose_spec (vertices index)).1
  have originalVertex (index : indices) : basisIndicator (originalBase index) = vertex index :=
    (Classical.choose_spec (vertices index)).2
  have coordinate (item : Item) :
      (∑ index, coeff index * vertex index item) = weight item := by
    have h := congrFun combo item
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have vertex_le_one (index : indices) (item : Item) : vertex index item ≤ 1 := by
    rw [← originalVertex index]
    by_cases hmem : item ∈ originalBase index <;> simp [basisIndicator, hmem]
  have vertex_nonneg (index : indices) (item : Item) : 0 ≤ vertex index item := by
    rw [← originalVertex index]
    by_cases hmem : item ∈ originalBase index <;> simp [basisIndicator, hmem]
  have vertex_one (index : indices) (positive : 0 < coeff index)
      (item : Item) (hitem : item ∈ core) : vertex index item = 1 := by
    have deficitSum : (∑ index, coeff index * (1 - vertex index item)) = 0 := by
      calc
        _ = ∑ index, (coeff index - coeff index * vertex index item) := by
          apply Finset.sum_congr rfl
          intro index _
          ring
        _ = (∑ index, coeff index) - ∑ index, coeff index * vertex index item := by
          rw [Finset.sum_sub_distrib]
        _ = 0 := by rw [coeffSum, coordinate, oneOnCore item hitem]; norm_num
    have termNonneg (other : indices) :
        0 ≤ coeff other * (1 - vertex other item) :=
      mul_nonneg (coeffNonneg other) (sub_nonneg.mpr (vertex_le_one other item))
    have chosenLe := Finset.single_le_sum (fun other _ => termNonneg other)
      (Finset.mem_univ index)
    rw [deficitSum] at chosenLe
    have termZero : coeff index * (1 - vertex index item) = 0 :=
      le_antisymm chosenLe (termNonneg index)
    rcases mul_eq_zero.mp termZero with coeffZero | valueZero
    · exact (ne_of_gt positive coeffZero).elim
    · linarith
  have vertex_zero (index : indices) (positive : 0 < coeff index)
      (item : Item) (hitem : item ∈ deleted) : vertex index item = 0 := by
    have termNonneg (other : indices) : 0 ≤ coeff other * vertex other item :=
      mul_nonneg (coeffNonneg other) (vertex_nonneg other item)
    have chosenLe := Finset.single_le_sum (fun other _ => termNonneg other)
      (Finset.mem_univ index)
    rw [coordinate, zeroOnDeleted item hitem] at chosenLe
    have termZero : coeff index * vertex index item = 0 :=
      le_antisymm chosenLe (termNonneg index)
    rcases mul_eq_zero.mp termZero with coeffZero | valueZero
    · exact (ne_of_gt positive coeffZero).elim
    · exact valueZero
  have coreSubset (index : indices) (positive : 0 < coeff index) :
      core ⊆ originalBase index := by
    intro item hitem
    have hvalue : basisIndicator (originalBase index) item = 1 := by
      rw [originalVertex index]
      exact vertex_one index positive item hitem
    by_contra notMem
    simp [basisIndicator, notMem] at hvalue
  have baseDisjointDeleted (index : indices) (positive : 0 < coeff index) :
      Disjoint (originalBase index) deleted :=
    Set.disjoint_left.mpr fun item hbase hdeleted => by
      have hvalue : basisIndicator (originalBase index) item = 0 := by
        rw [originalVertex index]
        exact vertex_zero index positive item hdeleted
      simp [basisIndicator, hbase] at hvalue
  have coreUnionResidual (index : indices) (positive : 0 < coeff index) :
      core ∪ (originalBase index \ core) = originalBase index := by
    ext item
    constructor
    · rintro (hcore | ⟨hbase, _⟩)
      · exact coreSubset index positive hcore
      · exact hbase
    · intro hbase
      by_cases hcore : item ∈ core
      · exact Or.inl hcore
      · exact Or.inr ⟨hbase, hcore⟩
  have coreDisjointResidual (index : indices) (positive : 0 < coeff index) :
      Disjoint core (originalBase index \ core) :=
    Set.disjoint_left.mpr fun item hcore hresidual => hresidual.2 hcore
  let residualBase (index : indices) : Set Item :=
    if 0 < coeff index then originalBase index \ core else Set.diff chosenBase core
  have residualBaseIsMinorBase (index : indices) :
      ((matroid ／ core) ＼ deleted).IsBase (residualBase index) := by
    by_cases positive : 0 < coeff index
    · have residualUnion : (originalBase index \ core) ∪ core = originalBase index := by
        rw [Set.union_comm, coreUnionResidual index positive]
      have residualCore : Disjoint (originalBase index \ core) core :=
        (coreDisjointResidual index positive).symm
      have residualDeleted : Disjoint (originalBase index \ core) deleted :=
        Set.disjoint_left.mpr fun item hresidual hdeleted =>
          (Set.disjoint_left.mp (baseDisjointDeleted index positive)) hresidual.1 hdeleted
      have hminor := (contractDelete_isBase_iff coreIndependent deletedCoindependent).2
        ⟨by rw [residualUnion]; exact originalBaseIsBase index,
          residualCore, residualDeleted⟩
      simpa [residualBase, positive] using hminor
    · simpa [residualBase, positive] using chosenMinorBase
  let residualWeight : Item → ℝ := fun item => weight item - basisIndicator core item
  have decomposition (item : Item) :
      (∑ index, coeff index * vertex index item) = basisIndicator core item +
        ∑ index, coeff index * basisIndicator (residualBase index) item := by
    calc
      _ = ∑ index, coeff index *
          (basisIndicator core item + basisIndicator (residualBase index) item) := by
        apply Finset.sum_congr rfl
        intro index _
        by_cases positive : 0 < coeff index
        · have indicatorSplit : basisIndicator (originalBase index) =
              basisIndicator core + basisIndicator (originalBase index \ core) := by
            calc
              basisIndicator (originalBase index) =
                  basisIndicator (core ∪ (originalBase index \ core)) := by
                rw [coreUnionResidual index positive]
              _ = basisIndicator core + basisIndicator (originalBase index \ core) :=
                basisIndicator_union_of_disjoint (coreDisjointResidual index positive)
          rw [← originalVertex index, indicatorSplit]
          simp [residualBase, positive]
        · have coeffZero : coeff index = 0 :=
            le_antisymm (le_of_not_gt positive) (coeffNonneg index)
          simp [coeffZero]
      _ = (∑ index, coeff index) * basisIndicator core item +
          ∑ index, coeff index * basisIndicator (residualBase index) item := by
        calc
          _ = ∑ index, (coeff index * basisIndicator core item +
              coeff index * basisIndicator (residualBase index) item) := by
            apply Finset.sum_congr rfl
            intro index _
            ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = basisIndicator core item +
          ∑ index, coeff index * basisIndicator (residualBase index) item := by
        rw [coeffSum]
        ring
  have residualCombination (item : Item) :
      residualWeight item =
        ∑ index, coeff index * basisIndicator (residualBase index) item := by
    have hcoordinate := coordinate item
    have hdecomposition := decomposition item
    dsimp [residualWeight]
    linarith
  change residualWeight ∈ convexHull ℝ
    (basisIndicators ((matroid ／ core) ＼ deleted))
  apply mem_convexHull_of_exists_fintype
    (s := basisIndicators ((matroid ／ core) ＼ deleted)) (x := residualWeight)
    coeff (fun index : indices => basisIndicator (residualBase index)) coeffNonneg coeffSum
  · intro index
    exact ⟨residualBase index, residualBaseIsMinorBase index, rfl⟩
  · funext item
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (residualCombination item).symm

/-- A partition into independent sets of uniform full rank is automatically balanced. -/
theorem independentPartition_card_eq_uniform_rank
  {Agent Item : Type*} [Fintype Agent] [DecidableEq Item]
  {matroid : Agent → Matroid Item} {items : Finset Item}
    {part : Agent → Finset Item} (partition : IndependentPartition matroid items part)
    {rank : ℕ} (groundCard : items.card = Fintype.card Agent * rank)
    (fullRank : ∀ agent, (matroid agent).eRk (items : Set Item) = (rank : ℕ∞)) :
    ∀ agent, (part agent).card = rank := by
  classical
  have part_le (agent : Agent) : (part agent).card ≤ rank := by
    have part_subset : part agent ⊆ items := by
      intro item hitem
      rw [← partition.cover]
      exact Finset.mem_biUnion.mpr ⟨agent, Finset.mem_univ _, hitem⟩
    have hle := (partition.indep agent).encard_le_eRk_of_subset
      (Finset.coe_subset.mpr part_subset)
    rw [Set.encard_coe_eq_coe_finsetCard, fullRank agent] at hle
    exact_mod_cast hle
  have sumParts : (∑ agent, (part agent).card) = Fintype.card Agent * rank := by
    rw [← Finset.card_biUnion partition.disjoint, partition.cover, groundCard]
  have sumAdjusted : (∑ agent, (rank - (part agent).card)) +
      ∑ agent, (part agent).card = Fintype.card Agent * rank := by
    calc
      _ = ∑ agent, ((rank - (part agent).card) + (part agent).card) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ agent, rank := by
        apply Finset.sum_congr rfl
        intro agent _
        exact Nat.sub_add_cancel (part_le agent)
      _ = _ := by simp [Nat.mul_comm]
  have sumDefects : (∑ agent, (rank - (part agent).card)) = 0 := by
    rw [sumParts] at sumAdjusted
    omega
  intro agent
  have hsingle := Finset.single_le_sum
    (fun other _ => Nat.zero_le (rank - (part other).card)) (Finset.mem_univ agent)
  rw [sumDefects] at hsingle
  have hle := part_le agent
  omega

/-- Small-rank threshold fibers are intervals, so affine interpolation preserves
feasibility between any two endpoint witnesses. -/
theorem thresholdFiber_affine_mem_of_small_rank
  {Item : Type*} [Fintype Item]
  {rank : ℕ} (positiveRank : 0 < rank)
    (properRank : rank < Fintype.card Item)
    (smallRank : min rank (Fintype.card Item - rank) ≤ 2)
    (data : RankIntervals Item rank) (weight : Item → ℝ)
    (positive : ∀ item, 0 < weight item) (strictUnit : ∀ item, weight item < 1)
    (total : ∑ item, weight item = rank) {first second parameter : ℝ}
    (hfirst : first ∈ thresholdFiber rank data.interval weight)
    (hsecond : second ∈ thresholdFiber rank data.interval weight)
    (hparameter : parameter ∈ Set.Icc (0 : ℝ) 1) :
    (1 - parameter) * first + parameter * second ∈ thresholdFiber rank data.interval weight := by
  classical
  obtain ⟨lo, hi, _, hfiber⟩ := thresholdFiber_eq_Icc_of_min_rank_corank_le_two
    positiveRank properRank smallRank data weight positive strictUnit total
  rw [hfiber] at hfirst hsecond ⊢
  rcases hfirst with ⟨hfirstLow, hfirstHigh⟩
  rcases hsecond with ⟨hsecondLow, hsecondHigh⟩
  rcases hparameter with ⟨hparameterLow, hparameterHigh⟩
  constructor
  · calc
      lo = (1 - parameter) * lo + parameter * lo := by ring
      _ ≤ (1 - parameter) * first + parameter * second :=
        add_le_add
          (mul_le_mul_of_nonneg_left hfirstLow (sub_nonneg.mpr hparameterHigh))
          (mul_le_mul_of_nonneg_left hsecondLow hparameterLow)
  · calc
      (1 - parameter) * first + parameter * second ≤
          (1 - parameter) * hi + parameter * hi :=
        add_le_add
          (mul_le_mul_of_nonneg_left hfirstHigh (sub_nonneg.mpr hparameterHigh))
          (mul_le_mul_of_nonneg_left hsecondHigh hparameterLow)
      _ = hi := by ring

private theorem singletonSupport_matroid
  {Item : Type*} [Finite Item] {support : Set Item} (nonempty : support.Nonempty) :
  ∃ matroid : Matroid Item, matroid.E = Set.univ ∧ matroid.eRank = 1 ∧
    ∀ base, matroid.IsBase base ↔ ∃ item, item ∈ support ∧ base = {item} := by
  classical
  obtain ⟨chosen, hchosen⟩ := nonempty
  let singleton : Set Item → Prop := fun base =>
    ∃ item, item ∈ support ∧ base = {item}
  have existsBase : ∃ base, singleton base := ⟨{chosen}, chosen, hchosen, rfl⟩
  have exchange : Matroid.ExchangeProperty singleton := by
    rintro _ _ ⟨first, ⟨_, rfl⟩⟩ ⟨second, ⟨hsecond, rfl⟩⟩ removed ⟨hmem, hout⟩
    have same : removed = first := by simpa using hmem
    subst removed
    refine ⟨second, ⟨by simp, ?_⟩, second, ?_⟩
    · intro hsecondInFirst
      exact hout (by simpa using (Set.mem_singleton_iff.mp hsecondInFirst).symm)
    · simpa [singleton] using
        (show singleton ({second} : Set Item) from ⟨second, ⟨hsecond, rfl⟩⟩)
  let matroid := Matroid.ofIsBaseOfFinite Set.finite_univ singleton existsBase exchange
    (fun _ _ => Set.subset_univ _)
  have hbase : matroid.IsBase {chosen} := ⟨chosen, hchosen, rfl⟩
  exact ⟨matroid, rfl, by simpa using hbase.encard_eq_eRank.symm, fun _ => Iff.rfl⟩

/-- At rank one, zero coordinates remove their singleton bases from the threshold
constraints. This gives the actual closed fiber on boundary faces as well as in
the strictly positive interior. -/
theorem thresholdFiber_one_eq_Icc_of_nonnegative
  {Item : Type*} [Fintype Item] (data : RankIntervals Item 1) (weight : Item → ℝ)
  (nonnegative : ∀ item, 0 ≤ weight item)
  (total : ∑ item, weight item = 1) :
  ∃ lo hi : ℝ, lo ≤ hi ∧
    thresholdFiber 1 data.interval weight = Set.Icc lo hi := by
  classical
  have supportNonempty : {item | 0 < weight item}.Nonempty := by
    by_contra h
    have zero (item : Item) : weight item = 0 :=
      le_antisymm (le_of_not_gt (fun positive => h ⟨item, positive⟩)) (nonnegative item)
    have sumZero : (∑ item, weight item) = 0 := by simp [zero]
    rw [total] at sumZero
    norm_num at sumZero
  have supportNonemptySubtype : Nonempty {item : Item // 0 < weight item} :=
    ⟨⟨Classical.choose supportNonempty, Classical.choose_spec supportNonempty⟩⟩
  have fiber_eq_support_intersection :
      thresholdFiber 1 data.interval weight =
        ⋂ item : {item : Item // 0 < weight item}, data.interval {item.val} := by
    ext threshold
    simp only [Set.mem_iInter]
    change ThresholdFeasible 1 data.interval weight threshold ↔
      ∀ item : {item : Item // 0 < weight item},
        threshold ∈ data.interval {item.val}
    constructor
    · rintro ⟨matroid, _, rank, feasible, allowed⟩ item
      apply allowed {item.val}
      by_contra notBase
      obtain ⟨indices, _, coeff, vertex, _, _, vertices, combo⟩ :=
        mem_convexHull_iff_exists_fintype.mp feasible
      have zero (index : indices) : vertex index item.val = 0 := by
        obtain ⟨base, baseIsBase, same⟩ := vertices index
        rw [← same]
        obtain ⟨member, rfl⟩ := Set.encard_eq_one.mp
          (baseIsBase.encard_eq_eRank.trans (by simpa using rank))
        have distinct : item.val ≠ member :=
          fun equal => notBase (equal ▸ baseIsBase)
        simp [basisIndicator, distinct]
      have atItem := congrFun combo item.val
      simp only [Finset.sum_apply, Pi.smul_apply, zero, smul_zero,
        Finset.sum_const_zero] at atItem
      exact item.property.ne' atItem.symm
    · intro allowed
      obtain ⟨matroid, ground, rank, bases⟩ := singletonSupport_matroid
        (support := {item | 0 < weight item}) supportNonempty
      have hpoly : weight ∈ basisPolytope matroid := by
        change weight ∈ convexHull ℝ (basisIndicators matroid)
        let chosen := Classical.choose supportNonempty
        let vertex (sample : Item) : Item → ℝ :=
          basisIndicator (if 0 < weight sample then {sample} else {chosen})
        apply mem_convexHull_of_exists_fintype weight vertex nonnegative total
        · intro sample
          by_cases positive : 0 < weight sample
          · refine ⟨{sample}, (bases _).2 ⟨sample, positive, rfl⟩, ?_⟩
            simp [vertex, positive]
          · refine ⟨{chosen}, (bases _).2
              ⟨chosen, Classical.choose_spec supportNonempty, rfl⟩, ?_⟩
            simp [vertex, positive]
        · funext item
          simp only [Finset.sum_apply, Pi.smul_apply]
          have term (sample : Item) :
              weight sample * vertex sample item =
                (if item = sample then weight sample else 0) := by
            by_cases positive : 0 < weight sample
            · by_cases equal : item = sample
              · subst item
                simp [vertex, basisIndicator, positive]
              · simp [vertex, basisIndicator, positive, equal]
            · have zero : weight sample = 0 :=
                le_antisymm (le_of_not_gt positive) (nonnegative sample)
              simp [vertex, basisIndicator, zero]
          calc
            (∑ sample, weight sample * vertex sample item) =
                ∑ sample, (if item = sample then weight sample else 0) := by
                  apply Finset.sum_congr rfl
                  intro sample _
                  exact term sample
            _ = weight item := by
              rw [Finset.sum_eq_single item]
              · simp
              · intro sample _ different
                rw [ite_eq_right (fun equal => different equal.symm)]
              · simp
      refine ⟨matroid, ground, by simpa using rank, hpoly, ?_⟩
      intro base baseIsBase
      obtain ⟨item, positive, rfl⟩ := (bases base).1 baseIsBase
      exact allowed ⟨item, positive⟩
  obtain ⟨lo, hi, hlohi, hintersection⟩ :=
    @finite_Icc_helly {item : Item // 0 < weight item} inferInstance
      supportNonemptySubtype
      (fun item => data.lower {item.val})
      (fun item => data.upper {item.val}) (by
        intro left right
        by_cases same : left.val = right.val
        · have sameSubtype : left = right := Subtype.ext same
          rw [sameSubtype]
          simpa only [Set.inter_self, Set.nonempty_Icc] using
            data.valid {right.val} (by simp)
        · have leftDiff : ({left.val} : Set Item) \ {right.val} = {left.val} := by
            ext item
            simp only [Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · exact And.left
            · intro h
              refine ⟨h, ?_⟩
              intro hr
              exact same (h.symm.trans hr)
          have rightDiff : ({right.val} : Set Item) \ {left.val} = {right.val} := by
            ext item
            simp only [Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · exact And.left
            · intro h
              refine ⟨h, ?_⟩
              intro hl
              exact same (hl.symm.trans h)
          exact data.adjacent {left.val} {right.val} (by simp) (by simp)
            (by simp [leftDiff]) (by simp [rightDiff]))
  refine ⟨lo, hi, hlohi, ?_⟩
  rw [fiber_eq_support_intersection]
  simpa [RankIntervals.interval] using hintersection

/-- The finite end of the identical-items argument: if l1-rounding supplies a
complete independent partition at every accuracy and its deletion intervals
approach one common threshold, one allocation has an exact common threshold. -/
theorem exists_balanced_partition_with_common_threshold
  {n : ℕ} {Item Sample : Type*} [Nonempty (Fin n)] [Fintype Item] [DecidableEq Item]
  (matroid : Fin n → Matroid Item) (samples : Fin n → Finset Sample)
  (base : Fin n → Sample → Finset Item) (weight : Fin n → Sample → ℝ)
  (row approx : Fin n → Item → ℝ)
    (hbase : ∀ agent sample, sample ∈ samples agent →
      (matroid agent).IsBase (base agent sample : Set Item))
    (hweight : ∀ agent sample, sample ∈ samples agent → 0 ≤ weight agent sample)
    (htotal : ∀ agent, ∑ sample ∈ samples agent, weight agent sample = 1)
    (happrox : ∀ agent item, approx agent item = ∑ sample ∈ samples agent,
      if item ∈ base agent sample then weight agent sample else 0)
    (hcolumns : ∀ item, ∑ agent, row agent item = 1)
    (herror : ∀ agent, ∑ item, |row agent item - approx agent item| <
      1 / (Fintype.card (Fin n) : ℝ))
    (rank : ℕ) (groundCard : Fintype.card Item = Fintype.card (Fin n) * rank)
    (fullRank : ∀ agent,
      (matroid agent).eRk ((Finset.univ : Finset Item) : Set Item) = (rank : ℕ∞))
    (pieceProperty : Finset Item → Prop)
    (hpieceProperty : ∀ (part : Fin n → Finset Item),
      IndependentPartition matroid Finset.univ part →
      (∀ agent, (part agent).card = rank) → ∀ agent, pieceProperty (part agent))
    (lower upper : Finset Item → ℝ)
    (happroxThreshold : ∀ (η : ℝ), 0 < η → ∀ (part : Fin n → Finset Item),
      IndependentPartition matroid Finset.univ part →
      ∃ threshold : ℝ, ∃ localThreshold : Fin n → ℝ,
        (∀ agent, localThreshold agent ∈ Set.Icc (lower (part agent)) (upper (part agent))) ∧
        (∀ agent, |localThreshold agent - threshold| ≤ η)) :
    ∃ (part : Fin n → Finset Item),
      IndependentPartition matroid Finset.univ part ∧
      (∀ agent, (part agent).card = rank) ∧
      (∀ agent, pieceProperty (part agent)) ∧
      ∃ threshold : ℝ, ∀ agent,
        threshold ∈ Set.Icc (lower (part agent)) (upper (part agent)) := by
  classical
  obtain ⟨rounded, hrounded⟩ := exists_independentPartition_of_l1_error
    matroid samples base weight row approx hbase hweight htotal happrox hcolumns herror
  let candidates : Finset (Fin n → Finset Item) := {rounded}
  have hnear : ∀ η : ℝ, 0 < η → ∃ part ∈ candidates,
      ∃ threshold : ℝ, ∃ localThreshold : Fin n → ℝ,
        (∀ agent, localThreshold agent ∈ Set.Icc (lower (part agent)) (upper (part agent))) ∧
        (∀ agent, |localThreshold agent - threshold| ≤ η) := by
    intro η hη
    obtain ⟨threshold, localThreshold, hinterval, hclose⟩ :=
      happroxThreshold η hη rounded hrounded
    refine ⟨rounded, Finset.mem_singleton_self _,
      threshold, localThreshold, hinterval, hclose⟩
  obtain ⟨part, hmem, threshold, hthreshold⟩ := exists_common_deletion_threshold
    candidates (fun part agent => lower (part agent))
      (fun part agent => upper (part agent)) hnear
  have part_eq : part = rounded := by simpa [candidates] using hmem
  subst part
  let partition := hrounded
  have fullRankFinset (agent : Fin n) :
      (matroid agent).eRk ((Finset.univ : Finset Item) : Set Item) = (rank : ℕ∞) := by
    simpa using fullRank agent
  have balanced := independentPartition_card_eq_uniform_rank partition
    (by simpa using groundCard) fullRankFinset
  exact ⟨rounded, partition, balanced, hpieceProperty rounded partition balanced,
    threshold, hthreshold⟩


end FairDivision.BF.Addendum.IdenticalItemsExistence
