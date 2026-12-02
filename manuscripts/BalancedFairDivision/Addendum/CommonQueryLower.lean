import BalancedFairDivision.Addendum.Definitions

/-! Hidden-set common valuations for the balanced query lower bounds. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

def hiddenThresholdValue {m : ℕ} (hidden : Finset (Fin m)) (threshold : ℕ)
    (B : Finset (Fin m)) : ℝ :=
  if threshold ≤ (B ∩ hidden).card then 1 else 0

private theorem marked_card_le_residual_add_one {m : ℕ}
    {hidden B D : Finset (Fin m)} (hD : D.card ≤ 1) :
    (B ∩ hidden).card ≤ ((B \ D) ∩ hidden).card + 1 := by
  have hsub : B ∩ hidden ⊆ ((B \ D) ∩ hidden) ∪ D := by
    intro item hitem
    simp only [Finset.mem_inter] at hitem
    by_cases deleted : item ∈ D
    · exact Finset.mem_union_right _ deleted
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hitem.1, deleted⟩, hitem.2⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hD _))

/-- The common threshold valuation is fair exactly when every bundle has its quota. -/
theorem hiddenThreshold_isEF11_iff {n m threshold : ℕ} (A : Allocation n m)
    (hidden : Finset (Fin m)) (hcard : hidden.card = n * threshold) :
    IsEF11 (fun _ => hiddenThresholdValue hidden threshold) A ↔
      ∀ i, (bundle A i ∩ hidden).card = threshold := by
  classical
  have hfiber (i : Fin n) : hidden.filter (fun item => A item = i) = bundle A i ∩ hidden := by
    ext item
    simp [bundle, and_comm]
  have hsum : ∑ i : Fin n, (bundle A i ∩ hidden).card = n * threshold := by
    simpa only [hfiber, hcard] using
      (Finset.card_eq_sum_card_fiberwise (s := hidden) (t := Finset.univ) (f := A)
        (fun _ _ => Finset.mem_univ _)).symm
  constructor
  · intro fair
    have noGap (i j : Fin n) : ¬ ((bundle A i ∩ hidden).card < threshold ∧
        threshold < (bundle A j ∩ hidden).card) := by
      rintro ⟨below, above⟩
      obtain ⟨C, G, _, hG, ordered⟩ := fair i j
      have own : ((bundle A i \ C) ∩ hidden).card < threshold :=
        (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset subset_rfl)).trans_lt below
      have other : threshold ≤ ((bundle A j \ G) ∩ hidden).card := by
        have bound := marked_card_le_residual_add_one (hidden := hidden) (B := bundle A j) hG.2
        omega
      simp [hiddenThresholdValue, not_le.mpr own, other] at ordered
      norm_num at ordered
    have notBelow : ∀ i, threshold ≤ (bundle A i ∩ hidden).card := by
      intro i
      by_contra! below
      have upper (j : Fin n) (hj : j ∈ Finset.univ) :
          (bundle A j ∩ hidden).card ≤ threshold :=
        Nat.le_of_not_gt (fun above => noGap i j ⟨below, above⟩)
      have strict := Finset.sum_lt_sum upper ⟨i, Finset.mem_univ i, below⟩
      simp [hsum] at strict
    intro i
    by_contra ne
    have strict := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => notBelow j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (notBelow i) (Ne.symm ne)⟩
    simp [hsum] at strict
  · intro exactCounts i j
    refine ⟨∅, ∅, by simp [CanDeleteOne], by simp [CanDeleteOne], ?_⟩
    simp [hiddenThresholdValue, exactCounts]

open scoped Classical in
/-- Count the hidden subsets of the core of size `n * threshold` for which `A` is EF11. -/
theorem card_hiddenThreshold_fair {n m : ℕ} (A : Allocation n m)
    (core : Finset (Fin m)) (threshold : ℕ) :
    ((core.powersetCard (n * threshold)).filter fun hidden =>
      IsEF11 (fun _ => hiddenThresholdValue hidden threshold) A).card =
      ∏ i : Fin n, Nat.choose (core ∩ bundle A i).card threshold := by
  classical
  let good := (core.powersetCard (n * threshold)).filter fun hidden =>
    IsEF11 (fun _ => hiddenThresholdValue hidden threshold) A
  let choices (i : Fin n) := (core ∩ bundle A i).powersetCard threshold
  let split (hidden : Finset (Fin m)) (i : Fin n) := bundle A i ∩ hidden
  let join (pieces : Fin n → Finset (Fin m)) :=
    core.filter fun item => item ∈ pieces (A item)
  have mem_good (hidden : Finset (Fin m)) : hidden ∈ good ↔
      hidden ⊆ core ∧ hidden.card = n * threshold ∧ ∀ i, (split hidden i).card = threshold := by
    simp only [good, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, fair⟩
      exact ⟨hsub, hcard, (hiddenThreshold_isEF11_iff A hidden hcard).mp fair⟩
    · rintro ⟨hsub, hcard, quotas⟩
      exact ⟨⟨hsub, hcard⟩, (hiddenThreshold_isEF11_iff A hidden hcard).mpr quotas⟩
  have mem_piece {pieces : Fin n → Finset (Fin m)}
      (hpieces : pieces ∈ Fintype.piFinset choices) (i : Fin n) :
      pieces i ⊆ core ∩ bundle A i ∧ (pieces i).card = threshold :=
    Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hpieces i)
  have split_join {pieces : Fin n → Finset (Fin m)}
      (hpieces : pieces ∈ Fintype.piFinset choices) (i : Fin n) :
      split (join pieces) i = pieces i := by
    ext item
    simp only [split, join, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hagent, _, hitem⟩
      have owner : A item = i := by simpa [bundle] using hagent
      simpa only [owner] using hitem
    · intro hitem
      obtain ⟨hcore, hagent⟩ := Finset.mem_inter.mp ((mem_piece hpieces i).1 hitem)
      have owner : A item = i := by simpa [bundle] using hagent
      exact ⟨hagent, hcore, by simpa only [owner] using hitem⟩
  calc
    good.card = (Fintype.piFinset choices).card := by
      refine Finset.card_nbij' split join ?_ ?_ ?_ ?_
      · intro hidden hhidden
        obtain ⟨hsub, _, quotas⟩ := (mem_good hidden).mp hhidden
        apply Fintype.mem_piFinset.mpr
        intro i
        refine Finset.mem_powersetCard.mpr ⟨?_, quotas i⟩
        intro item hitem
        obtain ⟨hagent, hhiddenItem⟩ := Finset.mem_inter.mp hitem
        exact Finset.mem_inter.mpr ⟨hsub hhiddenItem, hagent⟩
      · intro pieces hpieces
        have quotas (i : Fin n) : (split (join pieces) i).card = threshold := by
          rw [split_join hpieces]
          exact (mem_piece hpieces i).2
        refine (mem_good (join pieces)).mpr ⟨Finset.filter_subset _ _, ?_, quotas⟩
        calc
          (join pieces).card = ∑ i : Fin n, ((join pieces).filter fun item => A item = i).card :=
            Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := A)
              (fun _ _ => Finset.mem_univ _)
          _ = ∑ _i : Fin n, threshold := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hfiber : (join pieces).filter (fun item => A item = i) = split (join pieces) i := by
              ext item
              simp [split, bundle, and_comm]
            rw [hfiber, quotas]
          _ = n * threshold := by simp
      · intro hidden hhidden
        have hsub := ((mem_good hidden).mp hhidden).1
        ext item
        simp only [join, split, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun hitem => hitem.2.2, fun hitem => ⟨hsub hitem, by simp [bundle], hitem⟩⟩
      · intro pieces hpieces
        exact funext (split_join hpieces)
    _ = _ := by simp [choices, Fintype.card_piFinset]

open scoped Classical in
/-- For padded one-bit transcripts, at most `2^queries` fixed outputs can contribute successes. -/
theorem card_successes_le_two_pow_mul {Input Output : Type*} (inputs : Finset Input)
    {queries bound : ℕ} (transcript : Input → (Fin queries → Bool))
    (output : (Fin queries → Bool) → Output) (correct : Input → Output → Prop)
    (perOutput : ∀ result, (inputs.filter fun input => correct input result).card ≤ bound) :
    (inputs.filter fun input => correct input (output (transcript input))).card ≤
      2 ^ queries * bound := by
  classical
  let successes := inputs.filter fun input => correct input (output (transcript input))
  calc
    successes.card = ∑ bits : Fin queries → Bool,
        (successes.filter fun input => transcript input = bits).card :=
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := transcript)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _bits : Fin queries → Bool, bound := by
      refine Finset.sum_le_sum fun bits _ => le_trans (Finset.card_le_card ?_) (perOutput (output bits))
      intro input hinput
      obtain ⟨hsuccess, hbits⟩ := Finset.mem_filter.mp hinput
      obtain ⟨hin, hok⟩ := Finset.mem_filter.mp hsuccess
      exact Finset.mem_filter.mpr ⟨hin, by simpa only [hbits] using hok⟩
    _ = _ := by simp [Nat.mul_comm]


end FairDivision.BF.Addendum
