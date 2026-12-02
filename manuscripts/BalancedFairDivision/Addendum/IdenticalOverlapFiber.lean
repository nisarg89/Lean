import BalancedFairDivision.Addendum.IdenticalCandidateGeometry
import BalancedFairDivision.Addendum.IdenticalFixedCoreFiber
import BalancedFairDivision.Addendum.IdenticalFractionalRankBound
import BalancedFairDivision.Addendum.IdenticalHeadlineIntersectionJ
import BalancedFairDivision.Addendum.IdenticalHeadlineOverlapSumQ
import BalancedFairDivision.Addendum.IdenticalHeadlineOverlapThresholdCompact

/-! The actual compact threshold graph has nonempty interval fibers on the overlap domain.
The optional coordinate is ordered as `WithBot (Fin m)` for the two-block test; the
valuation always ignores it. When `n` divides `m` the unused dummy is a fixed zero.
At rank zero the existing graph uses the real empty-infimum/supremum convention, giving
`[0, 0]`; no deletion of an empty basis is asserted. -/

set_option autoImplicit false

open scoped BigOperators ENat

namespace FairDivision.BF.Addendum.IdenticalOverlapFiber

open Matroid
open IdenticalFixedCoreFiber IdenticalFractionalRankBound
open IdenticalHeadlineFaceCore (pieceOverlap_mem_unit)
open IdenticalHeadlineOverlapEndpoints (twoIntervalOverlap card_fractional_cells_le_four)
open BalancedFairDivision.Addendum.IdenticalCandidateGeometry
open BalancedFairDivision.Addendum.IdenticalHeadlineEndpointDelete
open BalancedFairDivision.Addendum.IdenticalHeadlineIntersectionJ
open BalancedFairDivision.Addendum.IdenticalHeadlineOverlapDomain
open BalancedFairDivision.Addendum.IdenticalHeadlineOverlapSumQ
open BalancedFairDivision.Addendum.IdenticalHeadlineOverlapThresholdCompact
open BalancedFairDivision.Addendum.IdenticalHeadlineThresholdGraphDischarged (Admissible)
open BalancedFairDivision.Addendum.IdenticalItemsSmallRank

private def zeros {Item : Type*} (x : Item → ℝ) : Set Item := {i | x i = 0}

private def Candidate {Item : Type*} (x : Item → ℝ) (B : Set Item) : Prop :=
  ones x ⊆ B ∧ Disjoint B (zeros x)

/-- The admissibility predicate on the original augmented ground; `none` is ignored. -/
def augmentedTwoBlocks {m : ℕ} (B : Set (Option (Fin m))) : Prop :=
  @realTwoBlocks (WithBot (Fin m)) inferInstance ⊥ B

private def augmentedValue {m : ℕ} (value : Set (Fin m) → ℝ) (B : Set (Option (Fin m))) : ℝ :=
  value (Option.some ⁻¹' B)

private def deletionValues {m : ℕ} (value : Set (Fin m) → ℝ) (B : Set (Option (Fin m))) : Set ℝ :=
  augmentedValue value '' {D | ∃ e ∈ B, D = B \ {e} ∧ augmentedTwoBlocks D}

/-- The original interval from exactly one augmented deletion and its real value. -/
noncomputable def overlapJ {m : ℕ} (value : Set (Fin m) → ℝ) (B : Set (Option (Fin m))) : Set ℝ :=
  Set.Icc (sInf (deletionValues value B)) (sSup (deletionValues value B))

/-- The existing admissible-matroid graph specialized to the identical-items data. -/
noncomputable def overlapGraph (m n : ℕ) (value : Set (Fin m) → ℝ) :
    Set ((Option (Fin m) → ℝ) × ℝ) :=
  ⋃ i : Admissible augmentedTwoBlocks (ceilQuot m n),
    {p | p.1 ∈ overlapDomain m n ∩ basisPolytope i.1 ∧
      ∀ B : Set (Option (Fin m)), i.1.IsBase B → p.2 ∈ overlapJ value B}

theorem overlapGraph_isCompact (m n : ℕ) (value : Set (Fin m) → ℝ) :
    IsCompact (overlapGraph m n value) :=
  thresholdGraph_overlapDomain_isCompact m n (augmentedValue value) augmentedTwoBlocks _

private theorem image_some_ordConnected {m : ℕ} {A : Set (Fin m)} (hA : A.OrdConnected) :
    ((fun i : Fin m => (i : WithBot (Fin m))) '' A).OrdConnected := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨haz, hzb⟩
  cases z with
  | bot => exact (not_le_of_gt (WithBot.bot_lt_coe a) haz).elim
  | coe i =>
    exact ⟨i, hA.out ha hb ⟨WithBot.coe_le_coe.mp haz, WithBot.coe_le_coe.mp hzb⟩, rfl⟩

private theorem augmentedTwoBlocks_of_real {m : ℕ} {B : Set (Option (Fin m))}
    (hB : TwoBlocks (Option.some ⁻¹' B)) : augmentedTwoBlocks B := by
  obtain ⟨A, C, h, hA, hC⟩ := hB
  have himage : Option.some '' (Option.some ⁻¹' B) = B \ {none} := by
    ext i
    cases i <;> simp
  change @TwoBlocks (WithBot (Fin m)) inferInstance (B \ {none})
  refine ⟨Option.some '' A, Option.some '' C, ?_, image_some_ordConnected hA,
    image_some_ordConnected hC⟩
  change B \ {none} = Option.some '' A ∪ Option.some '' C
  exact himage.symm.trans (by rw [h, Set.image_union])

private theorem candidate_twoBlocks {m n : ℕ} {x : Option (Fin m) → ℝ}
    (hx : x ∈ overlapDomain m n) {B : Set (Option (Fin m))} (hB : Candidate x B) :
    augmentedTwoBlocks B := by
  obtain ⟨l₁, r₁, l₂, r₂, ⟨_, h₁, hsep, h₂, _, _⟩, rfl⟩ := hx
  apply augmentedTwoBlocks_of_real
  apply twoBlocks_of_candidate h₁ hsep h₂
  · intro g hg
    exact hB.1 hg
  · intro g hg
    have hz : twoIntervalOverlap l₁ r₁ l₂ r₂ g ≠ 0 :=
      fun he => Set.disjoint_left.mp hB.2 hg he
    exact lt_of_le_of_ne (pieceOverlap_mem_unit h₁ h₂ hsep g).1 hz.symm

private abbrev FractionalCoords {Item : Type*} (x : Item → ℝ) := Remaining (ones x) (zeros x)

private def liftBase {Item : Type*} (x : Item → ℝ) (B : Set (FractionalCoords x)) : Set Item :=
  Subtype.val '' B ∪ ones x

private theorem lift_candidate {Item : Type*} (x : Item → ℝ) (B : Set (FractionalCoords x)) :
    Candidate x (liftBase x B) := by
  refine ⟨Set.subset_union_right, Set.disjoint_left.mpr ?_⟩
  rintro i (⟨j, _, rfl⟩ | hi) hz
  · exact j.property.2 hz
  · have h : (1 : ℝ) = 0 := (show x i = 1 from hi).symm.trans hz
    norm_num at h

private theorem candidate_inter {Item : Type*} {x : Item → ℝ} {A B : Set Item}
    (hA : Candidate x A) (hB : Candidate x B) : Candidate x (A ∩ B) :=
  ⟨fun _ hi => ⟨hA.1 hi, hB.1 hi⟩, hA.2.mono_left Set.inter_subset_left⟩

private theorem lift_sdiff {Item : Type*} (x : Item → ℝ) (A B : Set (FractionalCoords x)) :
    liftBase x A \ liftBase x B = Subtype.val '' (A \ B) := by
  have hA : Disjoint (Subtype.val '' A) (ones x) := Set.disjoint_left.mpr (by
    rintro _ ⟨i, _, rfl⟩ hi
    exact i.property.1.2 hi)
  unfold liftBase
  rw [Set.image_sdiff Subtype.val_injective]
  ext i
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨hi | hi, hn⟩
    · exact ⟨hi, fun hb => hn (Or.inl hb)⟩
    · exact (hn (Or.inr hi)).elim
  · exact fun ⟨hi, hn⟩ => ⟨Or.inl hi, fun hb =>
      hb.elim hn (Set.disjoint_left.mp hA hi)⟩

private theorem insert_inter_of_sdiff {Item : Type*} {A B : Set Item} {a : Item}
    (h : A \ B = {a}) : A = insert a (A ∩ B) ∧ a ∉ A ∩ B := by
  refine ⟨?_, ?_⟩
  · calc
      A = (A \ B) ∪ (A ∩ B) := by
        ext i
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
        tauto
      _ = insert a (A ∩ B) := by rw [h, Set.singleton_union]
  · intro ha
    have hd : a ∈ A \ B := by rw [h]; exact Set.mem_singleton a
    exact hd.2 ha.2

private theorem overlapJ_nonempty {m : ℕ} (value : Set (Fin m) → ℝ)
    {B : Set (Option (Fin m))} (hB : augmentedTwoBlocks B) : (overlapJ value B).Nonempty := by
  by_cases hne : B.Nonempty
  · exact @J_nonempty_realTwoBlocks (WithBot (Fin m)) inferInstance inferInstance
      (augmentedValue value) ⊥ B hne hB
  · have he : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst B
    simp [overlapJ, deletionValues, Real.sInf_empty, Real.sSup_empty]

private noncomputable def reducedIntervals {m n : ℕ} (value : Set (Fin m) → ℝ)
    {x : Option (Fin m) → ℝ} (hx : x ∈ overlapDomain m n) (r : ℕ) :
    RankIntervals (FractionalCoords x) r where
  lower B := sInf (deletionValues value (liftBase x B))
  upper B := sSup (deletionValues value (liftBase x B))
  valid B _ := Set.nonempty_Icc.mp (overlapJ_nonempty value (candidate_twoBlocks hx (lift_candidate x B)))
  adjacent A B _ _ hAB hBA := by
    have h₁ : (liftBase x A \ liftBase x B).encard = 1 := by
      rw [lift_sdiff, Subtype.val_injective.encard_image, hAB]
    have h₂ : (liftBase x B \ liftBase x A).encard = 1 := by
      rw [lift_sdiff, Subtype.val_injective.encard_image, hBA]
    obtain ⟨a, ha⟩ := Set.encard_eq_one.mp h₁
    obtain ⟨b, hb⟩ := Set.encard_eq_one.mp h₂
    obtain ⟨ha', han⟩ := insert_inter_of_sdiff ha
    obtain ⟨hb', hbn⟩ := insert_inter_of_sdiff hb
    rw [Set.inter_comm (liftBase x B) (liftBase x A)] at hb' hbn
    have htwo := candidate_twoBlocks hx (candidate_inter (lift_candidate x A) (lift_candidate x B))
    exact ⟨_, inter_value_mem_J_of_exchange (augmentedValue value) augmentedTwoBlocks
      (liftBase x A) (liftBase x B) a b ha' han hb' hbn htwo⟩

private theorem restrict_candidates {Item : Type*} [Fintype Item] (x : Item → ℝ)
    (interval : Set Item → Set ℝ) (r q : ℕ) (hq : r + (ones x).ncard = q) :
    thresholdFiber q (fun B => {t ∈ interval B | Candidate x B}) x = thresholdFiber q interval x := by
  let guarded (B : Set Item) : Set ℝ := {t ∈ interval B | Candidate x B}
  change thresholdFiber q guarded x = thresholdFiber q interval x
  rw [← hq, thresholdFiber_eq_fixedCore (ones x) (zeros x) r guarded x (fun _ h => h) (fun _ h => h),
    thresholdFiber_eq_fixedCore (ones x) (zeros x) r interval x (fun _ h => h) (fun _ h => h)]
  have hguard : (fun B : Set (FractionalCoords x) => guarded (liftBase x B)) =
      (fun B : Set (FractionalCoords x) => interval (liftBase x B)) := by
    funext B
    ext t
    exact ⟨fun ht => ht.1, fun ht => ⟨ht, lift_candidate x B⟩⟩
  exact congrArg (fun family => thresholdFiber r family (fun i : FractionalCoords x => x i.val))
    hguard

/-- The fiber of the compact graph agrees with the unrestricted threshold fiber.
For the reverse inclusion, first reduce to mandatory/eligible bases, then filter. -/
theorem mem_overlapGraph_iff {m n : ℕ} (value : Set (Fin m) → ℝ)
    {x : Option (Fin m) → ℝ} (hx : x ∈ overlapDomain m n)
    (r : ℕ) (hq : r + (ones x).ncard = ceilQuot m n) (t : ℝ) :
    (x, t) ∈ overlapGraph m n value ↔ t ∈ thresholdFiber (ceilQuot m n) (overlapJ value) x := by
  constructor
  · intro ht
    obtain ⟨⟨M, hE, hRank, _⟩, ⟨_, hPoly⟩, hJ⟩ := Set.mem_iUnion.mp ht
    exact ⟨M, hE, hRank, hPoly, hJ⟩
  · intro ht
    rw [← restrict_candidates x (overlapJ value) r _ hq] at ht
    obtain ⟨M, hE, hRank, hPoly, hJ⟩ := ht
    exact Set.mem_iUnion.mpr ⟨⟨M, hE, hRank, fun B hB => candidate_twoBlocks hx (hJ B hB).2⟩,
      ⟨hx, hPoly⟩, fun B hB => (hJ B hB).1⟩

private def coordEquiv {Item : Type*} (x : Item → ℝ) (hunit : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    FractionalCoords x ≃ Fractional x where
  toFun i := ⟨i.val, lt_of_le_of_ne (hunit i.val).1 (Ne.symm i.property.2),
    lt_of_le_of_ne (hunit i.val).2 i.property.1.2⟩
  invFun i := ⟨i.val, ⟨⟨Set.mem_univ _, i.property.2.ne⟩, i.property.1.ne'⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem overlap_unit {m n : ℕ} (hn : 0 < n) {x : Option (Fin m) → ℝ}
    (hx : x ∈ overlapDomain m n) : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨l₁, r₁, l₂, r₂, ⟨_, h₁, hsep, h₂, _, _⟩, rfl⟩ := hx
  intro i
  cases i with
  | some g => exact pieceOverlap_mem_unit h₁ h₂ hsep g
  | none =>
    have hmul : n * ceilQuot m n ≤ m + n - 1 := by
      unfold ceilQuot
      simpa [Nat.mul_comm] using Nat.mul_div_le (m + n - 1) n
    have hd : n * ceilQuot m n - m ≤ n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    change 0 ≤ dummyValue m n ∧ dummyValue m n ≤ 1
    exact ⟨div_nonneg (Nat.cast_nonneg _) hnR.le, (div_le_one hnR).mpr (by exact_mod_cast hd)⟩

/-- Every section of the actual overlap graph is a nonempty closed interval, including
integral points where it is the original deletion interval of the unique fixed core. -/
theorem overlapGraph_fiber_eq_Icc {m n : ℕ} (hn : 0 < n) (value : Set (Fin m) → ℝ)
    {x : Option (Fin m) → ℝ} (hx : x ∈ overlapDomain m n) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ {t | (x, t) ∈ overlapGraph m n value} = Set.Icc lo hi := by
  classical
  letI : Fintype (Fractional x) := Fintype.ofFinite _
  letI : Fintype (FractionalCoords x) := Fintype.ofFinite _
  have hunit := overlap_unit hn hx
  have htotal := overlapDomain_sum_eq_ceilQuot m n hn hx
  have hreal : (@Finset.filter (Fin m) (fun g => 0 < x (some g) ∧ x (some g) < 1)
      (Classical.decPred _) Finset.univ).card ≤ 4 := by
    obtain ⟨l₁, r₁, l₂, r₂, ⟨_, h₁, _, h₂, _, _⟩, rfl⟩ := hx
    exact card_fractional_cells_le_four l₁ r₁ l₂ r₂ h₁ h₂
  obtain ⟨_, hadd, hsum, hsmall, hcases⟩ := fractional_rank_bound x _ hunit htotal hreal
  let r := ceilQuot m n - (ones x).ncard
  have hgraph : {t | (x, t) ∈ overlapGraph m n value} =
      thresholdFiber (ceilQuot m n) (overlapJ value) x := by
    ext t
    exact mem_overlapGraph_iff value hx r hadd t
  have hrank : r + (ones x).ncard = ceilQuot m n := hadd
  rw [hgraph, ← hrank]
  let e := coordEquiv x hunit
  rcases hcases with ⟨hempty, hrzero⟩ | ⟨hpos, hlt⟩
  · haveI : IsEmpty (FractionalCoords x) := ⟨fun i => hempty.false (e i)⟩
    have hfiber := thresholdFiber_eq_interval_of_fixedCore_integral (ones x) (zeros x)
      (overlapJ value) x (fun _ h => h) (fun _ h => h)
    have hne := overlapJ_nonempty value (candidate_twoBlocks hx (show Candidate x (ones x) from by
      simpa only [liftBase, Set.image_empty, Set.empty_union] using lift_candidate x ∅))
    change r = 0 at hrzero
    rw [hrzero, Nat.zero_add, hfiber]
    exact ⟨_, _, Set.nonempty_Icc.mp hne, rfl⟩
  · have hcard := Fintype.card_congr e
    have hsum' : (∑ i : FractionalCoords x, x i.val) = (r : ℝ) := by
      calc
        _ = ∑ i : Fractional x, x i.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = _ := hsum
    exact thresholdFiber_eq_Icc_of_fixedCore_smallRank (ones x) (zeros x) r (overlapJ value) x
      (fun _ h => h) (fun _ h => h) (reducedIntervals value hx r) (fun _ => rfl) hpos
      (by rwa [hcard]) (by rwa [hcard]) (fun i => (e i).property.1)
      (fun i => (e i).property.2) hsum'


end FairDivision.BF.Addendum.IdenticalOverlapFiber
