import BalancedFairDivision.Addendum.ItemsThreePoolBases
import BalancedFairDivision.Addendum.ItemsThreeExchangeArithmetic
import FairDivision.Topology.ExchangeScoreInterpolation
import Mathlib.Topology.Path

/-! Actual owner-specific witnesses along a single augmented exchange. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePoolEdgeScore

open ItemsThreeModel ItemsThreeBoundedIntervals ItemsThreePoolBases
open PoolExchangeConnectivity FairDivision.Topology.ExchangeScoreInterpolation ItemsThreeExchangeArithmetic

private structure Residual {m : ℕ} (q : ℕ) (bundle residual : Finset (Fin m)) : Prop where
  subset : residual ⊆ bundle
  deletion : (bundle \ residual).card ≤ 1
  shape : HasAtMostIntervals 2 residual
  lower : q - 2 ≤ residual.card
  upper : residual.card ≤ q - 1

private theorem comparisons_of_residuals {n m q : ℕ} {v : Fin n → Finset (Fin m) → ℝ}
    {owner : Fin n} {score : Fin n → ℝ} {B : Finset (Fin m)}
    (lower : ∀ i, ∃ L, Residual q B L ∧ v i L ≤ score i)
    (upper : ∃ U, Residual q B U ∧ score owner ≤ v owner U) :
    PoolComparisons (q := q) v owner score B := by
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨L, valid, value⟩ := lower i
    refine ⟨B \ L, ⟨⟨Finset.sdiff_subset, valid.deletion⟩, ?_⟩, ?_⟩
    · rw [Finset.sdiff_sdiff_eq_self valid.subset]
      exact ⟨valid.shape, valid.lower, valid.upper⟩
    · simpa only [Finset.sdiff_sdiff_eq_self valid.subset] using value
  · obtain ⟨U, valid, value⟩ := upper
    refine ⟨B \ U, ⟨⟨Finset.sdiff_subset, valid.deletion⟩, ?_⟩, ?_⟩
    · rw [Finset.sdiff_sdiff_eq_self valid.subset]
      exact ⟨valid.shape, valid.lower, valid.upper⟩
    · simpa only [Finset.sdiff_sdiff_eq_self valid.subset] using value

private theorem erase_to_residual {m : ℕ} {B T : Finset (Fin m)} (inside : T ⊆ B)
    (removed : (B \ T).card = 1) : ∃ item ∈ B, B.erase item = T := by
  obtain ⟨item, single⟩ := Finset.card_eq_one.mp removed
  have present : item ∈ B \ T := by simp [single]
  refine ⟨item, (Finset.mem_sdiff.mp present).1, ?_⟩
  rw [← Finset.sdiff_singleton_eq_erase, ← single, Finset.sdiff_sdiff_eq_self inside]

private theorem card_diff_val {m : ℕ} (A B : Finset (Fin m)) :
    (A \ B).card = (A.map Fin.valEmbedding \ B.map Fin.valEmbedding).card := by
  rw [← Finset.map_sdiff, Finset.card_map]

private theorem choice_of_half {n m q : ℕ} (hq : 2 ≤ q)
    (v : Fin n → Finset (Fin m) → ℝ) (pool : Pool m (q - 1))
    {left right : AugmentedBase}
    (step : AugmentedStep (poolStock pool) (poolCredit pool) (q - 1) left right)
    (owner : Fin n) (score : Fin n → ℝ) (t : ℝ)
    (hHalf : HalfWitnesses (left.dummy || right.dummy) (baseValues v left) (baseValues v right)
      (fun i => v i (realItems m left.real ∩ realItems m right.real)) score owner t) :
    PoolChoice v owner score pool := by
  let L := realItems m left.real
  let R := realItems m right.real
  let B := L ∪ R
  let S := L ∩ R
  let unionDummy := left.dummy || right.dummy
  obtain ⟨leftInside, leftShape, leftCredit, leftSize⟩ := decoded_base_valid step.1
  obtain ⟨rightInside, rightShape, _, rightSize⟩ := decoded_base_valid step.2.1
  rcases hHalf.short_or_full with short | ⟨raised, upper⟩
  · exact ⟨L, dummyUse left.dummy, leftInside, leftCredit, leftShape,
      Or.inl ⟨leftSize, short.symm, hHalf.lower_from_start⟩⟩
  have mapL : L.map Fin.valEmbedding = left.real := map_realItems_of_subset step.1.inside
  have mapR : R.map Fin.valEmbedding = right.real := map_realItems_of_subset step.2.1.inside
  have mapB : B.map Fin.valEmbedding = left.real ∪ right.real := by
    change (L ∪ R).map Fin.valEmbedding = _
    rw [Finset.map_union, mapL, mapR]
  have mapS : S.map Fin.valEmbedding = left.real ∩ right.real := by
    change (L ∩ R).map Fin.valEmbedding = _
    rw [Finset.map_inter, mapL, mapR]
  have arithmetic := exchange_cardinality step
  have fullSize : B.card + (dummyUse unionDummy : ℕ) = q := by
    rw [← Finset.card_map (f := Fin.valEmbedding) (s := B), mapB, dummyUse_val]
    exact arithmetic.1.trans (Nat.sub_add_cancel (by omega))
  have fullShape : HasAtMostIntervals 2 B := (twoIntervals_map_val_iff B).mp
    (by rw [mapB]; exact step.intervals.1)
  have interShape : HasAtMostIntervals 2 S := (twoIntervals_map_val_iff S).mp
    (by rw [mapS]; exact step.intervals.2)
  have fullCredit : dummyUse unionDummy ≤ pool.val.2 := by
    apply dummyUse_le
    intro used
    have which : left.dummy = true ∨ right.dummy = true := by simpa [unionDummy] using used
    exact which.elim step.1.allowed step.2.1.allowed
  have leftBounds : q - 2 ≤ L.card ∧ L.card ≤ q - 1 := by
    have used := (dummyUse left.dummy).isLt
    change L.card + (dummyUse left.dummy : ℕ) = q - 1 at leftSize
    omega
  have rightBounds : q - 2 ≤ R.card ∧ R.card ≤ q - 1 := by
    have used := (dummyUse right.dummy).isLt
    change R.card + (dummyUse right.dummy : ℕ) = q - 1 at rightSize
    omega
  have leftDiff : (B \ L).card ≤ 1 := by
    rw [card_diff_val, mapB, mapL]
    exact arithmetic.2.1
  have rightDiff : (B \ R).card ≤ 1 := by
    rw [card_diff_val, mapB, mapR]
    exact arithmetic.2.2.1
  have leftInB : L ⊆ B := Finset.subset_union_left
  have rightInB : R ⊆ B := Finset.subset_union_right
  have leftResidual : Residual q B L :=
    ⟨leftInB, leftDiff, leftShape, leftBounds.1, leftBounds.2⟩
  have rightResidual : Residual q B R :=
    ⟨rightInB, rightDiff, rightShape, rightBounds.1, rightBounds.2⟩
  refine ⟨B, dummyUse unionDummy, Finset.union_subset leftInside rightInside, fullCredit,
    fullShape, Or.inr ⟨fullSize, comparisons_of_residuals
      (fun i => ⟨L, leftResidual, hHalf.lower_from_start i⟩) ⟨R, rightResidual, upper⟩, ?_⟩⟩
  intro zeroDummy
  have noDummy : unionDummy = false := by
    cases flag : unionDummy <;> simp [flag, dummyUse] at zeroDummy ⊢
  have exactFull : B.card = q := by simpa [zeroDummy] using fullSize
  obtain ⟨minusL, minusR, interRank⟩ := arithmetic.2.2.2 noDummy
  have interCount : S.card + 1 = q - 1 := by
    rw [← Finset.card_map (f := Fin.valEmbedding) (s := S), mapS]
    exact interRank
  by_cases early : t ≤ 1 / 4
  · have removeOne : (B \ L).card = 1 := by
      have total := Finset.card_sdiff_add_card_eq_card leftInB
      have smaller := leftBounds.2
      omega
    obtain ⟨g, hg, erase⟩ := erase_to_residual leftInB removeOne
    refine ⟨g, hg, ?_⟩
    rw [erase]
    have whole : Residual q L L :=
      ⟨Finset.Subset.rfl, by simp, leftShape, leftBounds.1, leftBounds.2⟩
    have intersection : Residual q L S :=
      ⟨Finset.inter_subset_left,
        by simp only [card_diff_val, mapL, mapS, minusL, le_refl],
        interShape, by omega, by omega⟩
    exact ⟨leftShape, comparisons_of_residuals
      (fun i => ⟨L, whole, hHalf.lower_from_start i⟩)
      ⟨S, intersection, hHalf.shorten_to_start noDummy early raised⟩⟩
  · have removeOne : (B \ R).card = 1 := by
      have total := Finset.card_sdiff_add_card_eq_card rightInB
      have smaller := rightBounds.2
      omega
    obtain ⟨g, hg, erase⟩ := erase_to_residual rightInB removeOne
    refine ⟨g, hg, ?_⟩
    rw [erase]
    have whole : Residual q R R :=
      ⟨Finset.Subset.rfl, by simp, rightShape, rightBounds.1, rightBounds.2⟩
    have intersection : Residual q R S :=
      ⟨Finset.inter_subset_right,
        by simp only [card_diff_val, mapR, mapS, minusR, le_refl],
        interShape, by omega, by omega⟩
    obtain ⟨upperFinish, lowerFinish⟩ :=
      hHalf.shorten_to_finish noDummy (le_of_not_ge early) raised
    refine ⟨rightShape, comparisons_of_residuals ?_ ⟨R, whole, upperFinish⟩⟩
    intro i
    exact (lowerFinish i).elim (fun h => ⟨R, whole, h⟩) (fun h => ⟨S, intersection, h⟩)

private theorem reverse_step {stock : Finset ℕ} {credit : Bool} {r : ℕ}
    {left right : AugmentedBase} (step : AugmentedStep stock credit r left right) :
    AugmentedStep stock credit r right left := by
  obtain ⟨hLeft, hRight, move⟩ := step
  refine ⟨hRight, hLeft, ?_⟩
  cases move with
  | real dummy edge => exact .real dummy edge.symm
  | dropDummy fresh => exact .takeDummy fresh
  | takeDummy fresh => exact .dropDummy fresh

theorem exists_single_exchange_score {n m q : ℕ} (hq : 2 ≤ q)
    (v : Fin n → Finset (Fin m) → ℝ) (pool : Pool m (q - 1))
    {left right : AugmentedBase}
    (step : AugmentedStep (poolStock pool) (poolCredit pool) (q - 1) left right) :
    ∃ path : Path (baseValues v left) (baseValues v right),
      ∀ t owner, PoolChoice v owner (path t) pool := by
  let L := baseValues v left
  let R := baseValues v right
  let S := fun i => v i (realItems m left.real ∩ realItems m right.real)
  let unionDummy := left.dummy || right.dummy
  let path : Path L R :=
    { toFun := fun t i => exchangeScore unionDummy (L i) (R i) (S i) t.val
      continuous_toFun := continuous_pi fun i =>
        (continuous_exchangeScore unionDummy (L i) (R i) (S i)).comp continuous_subtype_val
      source' := funext fun i => exchangeScore_zero unionDummy (L i) (R i) (S i)
      target' := funext fun i => exchangeScore_one unionDummy (L i) (R i) (S i) }
  refine ⟨path, ?_⟩
  intro t owner
  by_cases firstHalf : t.val ≤ 1 / 2
  · exact choice_of_half hq v pool step owner (path t) t.val
      (exchangeScore_left_witnesses unionDummy L R S owner t.property.1 firstHalf)
  · have half := exchangeScore_right_witnesses unionDummy L R S owner
      (le_of_not_ge firstHalf) t.property.2
    apply choice_of_half hq v pool (reverse_step step) owner (path t) (1 - t.val)
    have atPath : path t = fun i => exchangeScore unionDummy (L i) (R i) (S i) t.val := rfl
    rw [atPath]
    simpa only [unionDummy, L, R, S, Bool.or_comm, Finset.inter_comm] using half

theorem exists_pool_edge_score {n m q : ℕ} (hq : 2 ≤ q)
    (v : Fin n → Finset (Fin m) → ℝ) {small large : Pool m (q - 1)} (hle : small ≤ large)
    (left : PoolBase small) (right : PoolBase large) :
    ∃ path : Path (baseValues v left.val) (baseValues v right.val),
      ∀ t owner, PoolChoice v owner (path t) large := by
  have order : small.val.1 ⊆ large.val.1 ∧ small.val.2 ≤ large.val.2 := hle
  have stockLe : poolStock small ⊆ poolStock large := Finset.map_subset_map.mpr order.1
  have creditLe (used : poolCredit small = true) : poolCredit large = true := by
    have smallNonzero : small.val.2 ≠ 0 := of_decide_eq_true used
    apply decide_eq_true
    intro zero
    have belowZero : small.val.2 ≤ 0 := by simpa only [zero] using order.2
    exact smallNonzero (le_antisymm belowZero (Fin.zero_le _))
  have stockShape : TwoIntervals (poolStock large) :=
    (twoIntervals_map_val_iff _).mpr large.property.1
  have leftValid : ValidBase (poolStock large) (poolCredit large) (q - 1) left.val :=
    ⟨left.property.inside.trans stockLe, left.property.intervals,
      fun used => creditLe (left.property.allowed used), left.property.card_eq⟩
  have exchangePath := connected_of_pool_inclusion stockShape stockLe creditLe
    left.property right.property
  have scoreAlong (finish : AugmentedBase)
      (changes : AugmentedPath (poolStock large) (poolCredit large) (q - 1) left.val finish) :
      ∃ path : Path (baseValues v left.val) (baseValues v finish),
        ∀ t owner, PoolChoice v owner (path t) large := by
    induction changes with
    | refl =>
        exact ⟨Path.refl _, fun _ owner => choice_of_poolBase v large ⟨left.val, leftValid⟩ owner⟩
    | tail _ step earlier =>
        obtain ⟨before, beforeValid⟩ := earlier
        obtain ⟨after, afterValid⟩ := exists_single_exchange_score hq v large step
        refine ⟨before.trans after, ?_⟩
        intro t owner
        have inRange : before.trans after t ∈ Set.range before ∪ Set.range after := by
          rw [← Path.trans_range]
          exact Set.mem_range_self t
        rcases inRange with ⟨s, atS⟩ | ⟨s, atS⟩
        · rw [← atS]
          exact beforeValid s owner
        · rw [← atS]
          exact afterValid s owner
  exact scoreAlong right.val exchangePath


end FairDivision.BF.Addendum.ItemsThreePoolEdgeScore
