import BalancedFairDivision.Addendum.IdenticalItemsExistence
import Mathlib.Combinatorics.Matroid.Sum

/-! Restricting a threshold fiber to its unfixed coordinates pulls the interval family
back along the map adjoining the fixed core. -/

set_option autoImplicit false

open scoped BigOperators ENat
open Matroid

namespace FairDivision.BF.Addendum.IdenticalFixedCoreFiber

open IdenticalItemsExistence
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank

/-- Coordinates left after removing the fixed-one core and the fixed-zero set. -/
abbrev Remaining {Item : Type*} (core deleted : Set Item) :=
  ↥((Set.univ \ core) \ deleted)

private theorem exists_face_base {Item : Type*} {M : Matroid Item}
    {core deleted : Set Item} {weight : Item → ℝ}
    (hw : weight ∈ basisPolytope M) (hone : ∀ i ∈ core, weight i = 1)
    (hzero : ∀ i ∈ deleted, weight i = 0) :
    ∃ B, M.IsBase B ∧ core ⊆ B ∧ Disjoint B deleted := by
  classical
  obtain ⟨ι, _, coeff, vertex, hn, hs, hv, he⟩ := mem_convexHull_iff_exists_fintype.mp hw
  have hpos : ∃ j : ι, 0 < coeff j := by
    by_contra! h
    have hz : ∀ j, coeff j = 0 := fun j => le_antisymm (h j) (hn j)
    simp [hz] at hs
  obtain ⟨j, hj⟩ := hpos
  obtain ⟨B, hB, hBj⟩ := hv j
  have coord (i : Item) : (∑ k, coeff k * vertex k i) = weight i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he i
  have bounds (k : ι) (i : Item) : 0 ≤ vertex k i ∧ vertex k i ≤ 1 := by
    obtain ⟨A, _, hA⟩ := hv k
    rw [← hA]
    by_cases hi : i ∈ A <;> simp [basisIndicator, hi]
  refine ⟨B, hB, ?_, Set.disjoint_left.mpr ?_⟩
  · intro i hi
    by_contra hnot
    have hsum : (∑ k, coeff k * (1 - vertex k i)) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs, coord, hone i hi, sub_self]
    have hjle := Finset.single_le_sum
      (fun k _ => mul_nonneg (hn k) (sub_nonneg.mpr (bounds k i).2)) (Finset.mem_univ j)
    rw [hsum, ← hBj] at hjle
    exact (not_le_of_gt hj) (by simpa [basisIndicator, hnot] using hjle)
  · intro i hi hdel
    have hjle := Finset.single_le_sum (fun k _ => mul_nonneg (hn k) (bounds k i).1)
      (Finset.mem_univ j)
    rw [coord, hzero i hdel, ← hBj] at hjle
    exact (not_le_of_gt hj) (by simpa [basisIndicator, hi] using hjle)

private theorem restrict_indicator {Item : Type*} {R : Set Item} (B : Set Item) :
    (fun i : R => basisIndicator B i.val) = basisIndicator (Subtype.val ⁻¹' B : Set R) := by
  funext i
  rfl

private theorem image_union_core_encard {Item : Type*} [Fintype Item]
    {core deleted : Set Item} (B : Set (Remaining core deleted)) :
    (Subtype.val '' B ∪ core).encard = B.encard + (core.ncard : ℕ∞) := by
  have hd : Disjoint (Subtype.val '' B) core := Set.disjoint_left.mpr (by
    rintro _ ⟨i, _, rfl⟩ hi
    exact i.property.1.2 hi)
  rw [Set.encard_union_eq hd, Subtype.val_injective.encard_image, (Set.toFinite core).cast_ncard_eq]

private theorem sum_isBase_union {Item : Type*} {M N : Matroid Item}
    (h : Disjoint M.E N.E) {B C : Set Item} (hB : M.IsBase B) (hC : N.IsBase C) :
    (M.disjointSum N h).IsBase (B ∪ C) := by
  have hleft : (B ∪ C) ∩ M.E = B := by
    ext i
    constructor
    · rintro ⟨hi | hi, hm⟩
      · exact hi
      · exact (Set.disjoint_left.mp h hm (hC.subset_ground hi)).elim
    · exact fun hi => ⟨Or.inl hi, hB.subset_ground hi⟩
  have hright : (B ∪ C) ∩ N.E = C := by
    ext i
    constructor
    · rintro ⟨hi | hi, hn⟩
      · exact (Set.disjoint_left.mp h (hB.subset_ground hi) hn).elim
      · exact hi
    · exact fun hi => ⟨Or.inr hi, hC.subset_ground hi⟩
  rw [disjointSum_isBase_iff, hleft, hright]
  exact ⟨hB, hC, Set.union_subset_union hB.subset_ground hC.subset_ground⟩

private noncomputable def extendWeight {Item : Type*} (core deleted : Set Item) :
    (Remaining core deleted → ℝ) →ᵃ[ℝ] (Item → ℝ) := by
  classical
  let l : (Remaining core deleted → ℝ) →ₗ[ℝ] (Item → ℝ) :=
    LinearMap.pi (fun i => if h : i ∈ ((Set.univ \ core) \ deleted) then
      LinearMap.proj (⟨i, h⟩ : Remaining core deleted) else 0)
  exact l.toAffineMap + AffineMap.const ℝ (Remaining core deleted → ℝ) (basisIndicator core)

private theorem extendWeight_apply {Item : Type*} (core deleted : Set Item)
    (w : Remaining core deleted → ℝ) (i : Item) :
    extendWeight core deleted w i =
      (@dite ℝ (i ∈ ((Set.univ \ core) \ deleted)) (Classical.propDecidable _)
        (fun h => w ⟨i, h⟩) (fun _ => 0)) + basisIndicator core i := by
  classical
  change ((if h : i ∈ ((Set.univ \ core) \ deleted) then
    LinearMap.proj (⟨i, h⟩ : Remaining core deleted) else 0 :
      (Remaining core deleted → ℝ) →ₗ[ℝ] ℝ) w) + basisIndicator core i = _
  by_cases h : i ∈ ((Set.univ \ core) \ deleted)
  · simp only [dite_eq_left h, LinearMap.proj_apply]
  · simp only [dite_eq_right h, LinearMap.zero_apply]

/-- Fixing weights to one on `core` and zero on `deleted` changes the fiber only by
restricting the weights and evaluating the original interval on the lifted basis. -/
theorem thresholdFiber_eq_fixedCore {Item : Type*} [Fintype Item]
    (core deleted : Set Item) (rank : ℕ) (interval : Set Item → Set ℝ)
    (weight : Item → ℝ) (hone : ∀ i ∈ core, weight i = 1)
    (hzero : ∀ i ∈ deleted, weight i = 0) :
    thresholdFiber (rank + core.ncard) interval weight =
      thresholdFiber rank (fun B : Set (Remaining core deleted) => interval (Subtype.val '' B ∪ core))
        (fun i : Remaining core deleted => weight i.val) := by
  classical
  let R : Set Item := (Set.univ \ core) \ deleted
  have hcd : Disjoint core deleted := Set.disjoint_left.mpr fun i hi hd => by
    have h := (hone i hi).symm.trans (hzero i hd)
    norm_num at h
  have hRrange : Set.range (Subtype.val : R → Item) = R := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
  ext threshold
  change ThresholdFeasible (rank + core.ncard) interval weight threshold ↔
    ThresholdFeasible rank (fun B : Set R => interval (Subtype.val '' B ∪ core))
      (fun i : R => weight i.val) threshold
  constructor
  · rintro ⟨M, hground, hrank, hw, hinterval⟩
    obtain ⟨B, hB, hcore, hBdel⟩ := exists_face_base hw hone hzero
    have hI : M.Indep core := hB.indep.subset hcore
    have hcomp : (B \ core) ∪ core = B := by
      ext i
      change ((i ∈ B ∧ i ∉ core) ∨ i ∈ core) ↔ i ∈ B
      constructor
      · exact fun h => h.elim And.left (fun hi => hcore hi)
      · by_cases hi : i ∈ core <;> simp [hi]
    have hK : (M ／ core).Coindep deleted := by
      apply coindep_iff_subset_compl_isBase.mpr
      refine ⟨B \ core, hI.contract_isBase_iff.mpr ⟨by rw [hcomp]; exact hB,
        Set.disjoint_sdiff_left⟩, ?_⟩
      intro i hi
      rw [contract_ground, hground]
      exact ⟨⟨Set.mem_univ i, fun hc => Set.disjoint_left.mp hcd hc hi⟩,
        fun hb => Set.disjoint_left.mp hBdel hb.1 hi⟩
    let N := (M ／ core) ＼ deleted
    have hN : N.E = R := by simp [N, R, delete_ground, hground]
    let P := N.restrictSubtype R
    have hbase' (A : Set Item) : N.IsBasis' A R ↔ N.IsBase A := by
      rw [← hN, isBasis'_iff_isBasis, isBasis_ground_iff]
    have hbase (C : Set R) : P.IsBase C ↔ N.IsBase (Subtype.val '' C) :=
      restrictSubtype_isBase_iff.trans (hbase' _)
    have hlift (C : Set R) (hC : P.IsBase C) : M.IsBase (Subtype.val '' C ∪ core) :=
      ((contractDelete_isBase_iff hI hK).mp ((hbase C).mp hC)).1
    refine ⟨P, restrictSubtype_ground, ?_, ?_, fun C hC => hinterval _ (hlift C hC)⟩
    · obtain ⟨C, hC⟩ := P.exists_isBase
      have hc := (hlift C hC).encard_eq_eRank.trans hrank
      rw [image_union_core_encard, Nat.cast_add] at hc
      have hfinite : (core.ncard : ℕ∞) ≠ ⊤ := by
        rw [(Set.toFinite core).cast_ncard_eq]
        exact Set.encard_ne_top_iff.mpr (Set.toFinite core)
      exact hC.encard_eq_eRank.symm.trans (ENat.add_left_injective_of_ne_top hfinite hc)
    · have hface : (fun i => weight i - basisIndicator core i) ∈ basisPolytope N :=
        basisPolytope_contractDelete_face hI hK weight hw hone hzero
      let restrict : (Item → ℝ) →ₗ[ℝ] (R → ℝ) := LinearMap.pi fun i => LinearMap.proj i.val
      have hverts : restrict '' basisIndicators N ⊆ basisIndicators P := by
        rintro _ ⟨z, ⟨C, hC, rfl⟩, rfl⟩
        have himage : Subtype.val '' ((Subtype.val : R → Item) ⁻¹' C) = C :=
          Set.image_preimage_eq_iff.mpr (by rw [hRrange, ← hN]; exact hC.subset_ground)
        refine ⟨Subtype.val ⁻¹' C, (hbase _).mpr (by rw [himage]; exact hC), ?_⟩
        exact (restrict_indicator C).symm
      have hm : restrict (fun i => weight i - basisIndicator core i) ∈
          convexHull ℝ (restrict '' basisIndicators N) := by
        rw [← restrict.image_convexHull]
        exact ⟨_, hface, rfl⟩
      have heq : restrict (fun i => weight i - basisIndicator core i) = (fun i : R => weight i.val) := by
        funext i
        change weight i.val - basisIndicator core i.val = weight i.val
        simp [basisIndicator, i.property.1.2]
      rw [← heq]
      exact convexHull_mono hverts hm
  · rintro ⟨P, hP, hrank, hw, hinterval⟩
    let e : R ↪ Item := ⟨Subtype.val, Subtype.val_injective⟩
    let P' := P.mapEmbedding e
    have hP' : P'.E = R := by
      rw [mapEmbedding_ground_eq, hP, Set.image_univ]
      exact hRrange
    have hd₁ : Disjoint P'.E (freeOn core).E := by
      rw [hP', freeOn_ground]
      exact Set.disjoint_left.mpr fun _ hi hc => hi.1.2 hc
    let Q := P'.disjointSum (freeOn core) hd₁
    have hd₂ : Disjoint Q.E (loopyOn deleted).E := by
      rw [disjointSum_ground_eq, hP', freeOn_ground, loopyOn_ground]
      exact Set.disjoint_left.mpr (by
        rintro i (hi | hi) hd
        · exact hi.2 hd
        · exact Set.disjoint_left.mp hcd hi hd)
    let M := Q.disjointSum (loopyOn deleted) hd₂
    have hground : M.E = Set.univ := by
      change (Q.disjointSum (loopyOn deleted) hd₂).E = _
      rw [disjointSum_ground_eq, loopyOn_ground]
      change (P'.disjointSum (freeOn core) hd₁).E ∪ deleted = _
      rw [disjointSum_ground_eq, hP', freeOn_ground]
      ext i
      by_cases hc : i ∈ core <;> by_cases hd : i ∈ deleted <;> simp [R, hc, hd]
    have hlift (C : Set R) (hC : P.IsBase C) : M.IsBase (Subtype.val '' C ∪ core) := by
      have h' : P'.IsBase (Subtype.val '' C) := hC.mapEmbedding e
      have hQ : Q.IsBase (Subtype.val '' C ∪ core) :=
        sum_isBase_union hd₁ h' (freeOn_isBase_iff.mpr rfl)
      simpa only [Set.union_empty] using
        sum_isBase_union hd₂ hQ (loopyOn_isBase_iff.mpr rfl)
    refine ⟨M, hground, ?_, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := P.exists_isBase
      rw [← (hlift C hC).encard_eq_eRank, image_union_core_encard,
        hC.encard_eq_eRank, hrank, Nat.cast_add]
    · have hcall (i : Item) : extendWeight core deleted (fun j : R => weight j.val) i = weight i := by
        rw [extendWeight_apply]
        by_cases hc : i ∈ core
        · have hn : i ∉ R := fun hi => hi.1.2 hc
          rw [dite_eq_right hn]
          simp [basisIndicator, hc, hone i hc]
        · by_cases hd : i ∈ deleted
          · have hn : i ∉ R := fun hi => hi.2 hd
            rw [dite_eq_right hn]
            simp [basisIndicator, hc, hzero i hd]
          · have hi : i ∈ R := ⟨⟨Set.mem_univ i, hc⟩, hd⟩
            rw [dite_eq_left hi]
            simp [basisIndicator, hc]
      have hverts : extendWeight core deleted '' basisIndicators P ⊆ basisIndicators M := by
        rintro _ ⟨z, ⟨C, hC, rfl⟩, rfl⟩
        refine ⟨Subtype.val '' C ∪ core, hlift C hC, ?_⟩
        have hd : Disjoint (Subtype.val '' C) core := Set.disjoint_left.mpr (by
          rintro _ ⟨i, _, rfl⟩ hi
          exact i.property.1.2 hi)
        rw [basisIndicator_union_of_disjoint hd]
        funext i
        rw [extendWeight_apply]
        change basisIndicator (Subtype.val '' C) i + basisIndicator core i = _
        by_cases hi : i ∈ R
        · have hmem : i ∈ Subtype.val '' C ↔ (⟨i, hi⟩ : R) ∈ C := by
            constructor
            · rintro ⟨j, hj, he⟩
              exact (Subtype.ext he : j = ⟨i, hi⟩) ▸ hj
            · exact fun h => ⟨⟨i, hi⟩, h, rfl⟩
          rw [dite_eq_left hi]
          simp only [basisIndicator, hmem]
        · have hmem : i ∉ Subtype.val '' C := by
            rintro ⟨j, _, rfl⟩
            exact hi j.property
          rw [dite_eq_right hi]
          simp [basisIndicator, hmem]
      apply convexHull_mono hverts
      rw [← (extendWeight core deleted).image_convexHull]
      exact ⟨_, hw, funext hcall⟩
    · intro B hB
      change (Q.disjointSum (loopyOn deleted) hd₂).IsBase B at hB
      obtain ⟨A, Z, hA, hZ, _, rfl⟩ := hB.eq_union_image_of_disjointSum
      rw [loopyOn_isBase_iff] at hZ
      subst Z
      rw [Set.union_empty]
      change (P'.disjointSum (freeOn core) hd₁).IsBase A at hA
      obtain ⟨C, D, hC, hD, _, rfl⟩ := hA.eq_union_image_of_disjointSum
      rw [freeOn_isBase_iff] at hD
      subst D
      change (P.mapEmbedding e).IsBase C at hC
      have hC' := mapEmbedding_isBase_iff.mp hC
      have heq : Subtype.val '' ((Subtype.val : R → Item) ⁻¹' C) = C :=
        Set.image_preimage_eq_iff.mpr hC'.2
      have hallowed := hinterval ((Subtype.val : R → Item) ⁻¹' C) hC'.1
      change threshold ∈ interval (Subtype.val '' ((Subtype.val : R → Item) ⁻¹' C) ∪ core)
        at hallowed
      rwa [heq] at hallowed

/-- The strict small-rank result applies to the pulled-back family, not to a family
computed by performing new deletions in the reduced ground set. -/
theorem thresholdFiber_eq_Icc_of_fixedCore_smallRank {Item : Type*} [Fintype Item]
    (core deleted : Set Item) [Fintype (Remaining core deleted)]
    (rank : ℕ) (interval : Set Item → Set ℝ) (weight : Item → ℝ)
    (hone : ∀ i ∈ core, weight i = 1) (hzero : ∀ i ∈ deleted, weight i = 0)
    (data : RankIntervals (Remaining core deleted) rank)
    (hpull : ∀ B, data.interval B = interval (Subtype.val '' B ∪ core))
    (hpos : 0 < rank) (hlt : rank < Fintype.card (Remaining core deleted))
    (hsmall : min rank (Fintype.card (Remaining core deleted) - rank) ≤ 2)
    (positive : ∀ i : Remaining core deleted, 0 < weight i.val)
    (strictUnit : ∀ i : Remaining core deleted, weight i.val < 1)
    (total : ∑ i : Remaining core deleted, weight i.val = rank) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ thresholdFiber (rank + core.ncard) interval weight = Set.Icc lo hi := by
  classical
  rw [thresholdFiber_eq_fixedCore core deleted rank interval weight hone hzero, ← funext hpull]
  exact thresholdFiber_eq_Icc_of_min_rank_corank_le_two hpos hlt hsmall data _
    positive strictUnit total

/-- When all coordinates are fixed, the core's original interval is the whole fiber. -/
theorem thresholdFiber_eq_interval_of_fixedCore_integral {Item : Type*} [Fintype Item]
    (core deleted : Set Item) [IsEmpty (Remaining core deleted)]
    (interval : Set Item → Set ℝ) (weight : Item → ℝ)
    (hone : ∀ i ∈ core, weight i = 1) (hzero : ∀ i ∈ deleted, weight i = 0) :
    thresholdFiber core.ncard interval weight = interval core := by
  rw [← Nat.zero_add core.ncard,
    thresholdFiber_eq_fixedCore core deleted 0 interval weight hone hzero]
  have heq : (fun i : Remaining core deleted => weight i.val) = 0 :=
    funext fun i => isEmptyElim i
  rw [heq, thresholdFiber_zero, Set.image_empty, Set.empty_union]


end FairDivision.BF.Addendum.IdenticalFixedCoreFiber
