import EF1FPO.Core.Weights

/-! Deleting a bid that misses the ceiling price preserves the ceiling weights. -/

set_option autoImplicit false

open scoped BigOperators

namespace EF1FPO.Instance

variable (I : Instance)

/-- Zero one entry without changing the agent and good index types. -/
@[reducible] def deleteEntry (a : I.Agent) (b : I.Good) : Instance where
  n := I.n
  m := I.m
  hn := I.hn
  v i g := if i = a ∧ g = b then 0 else I.v i g
  nonneg i g := by split <;> simp [I.nonneg]

theorem deleteEntry_value (a : I.Agent) (b : I.Good) (i : I.Agent) (g : I.Good) :
    (I.deleteEntry a b).value i g = if i = a ∧ g = b then 0 else I.value i g := by
  change ((I.deleteEntry a b).v i g : ℝ) = _
  by_cases h : i = a ∧ g = b <;> simp [h]

private theorem deleteEntry_bid_le (a : I.Agent) (b : I.Good) (w : I.Weights)
    (hw : I.Positive w) (i : I.Agent) (g : I.Good) :
    (I.deleteEntry a b).bid w i g ≤ I.bid w i g := by
  unfold bid
  rw [I.deleteEntry_value]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  split
  · exact_mod_cast I.nonneg i g
  · exact le_rfl

private theorem deleteEntry_value_of_highest (a : I.Agent) (b : I.Good) (w : I.Weights)
    (hmiss : I.bid w a b < I.price w b) (i : I.Agent) (g : I.Good)
    (hi : I.IsHighestBidder w i g) : (I.deleteEntry a b).value i g = I.value i g := by
  rw [I.deleteEntry_value, ite_eq_right]
  rintro ⟨h, h'⟩
  subst i
  subst g
  exact hmiss.ne ((I.highest_bidder_iff_bid_eq_price w a b).mp hi)

private theorem deleteEntry_same_highest (a : I.Agent) (b : I.Good) (w : I.Weights)
    (hw : I.Positive w) (hmiss : I.bid w a b < I.price w b) :
    let J := I.deleteEntry a b
    (∀ g, J.price w g = I.price w g) ∧
      (∀ i g, J.IsHighestBidder w i g ↔ I.IsHighestBidder w i g) := by
  let J := I.deleteEntry a b
  have sameBid (i : I.Agent) (g : I.Good) (hi : I.IsHighestBidder w i g) :
      J.bid w i g = I.bid w i g := by
    unfold bid
    rw [I.deleteEntry_value_of_highest a b w hmiss i g hi]
  have forward (i : I.Agent) (g : I.Good) (hi : I.IsHighestBidder w i g) :
      J.IsHighestBidder w i g := fun j => by
    rw [sameBid i g hi]
    exact (I.deleteEntry_bid_le a b w hw j g).trans (hi j)
  have hp (g : I.Good) : J.price w g = I.price w g := by
    obtain ⟨i, hi⟩ := I.exists_highest_bidder w g
    rw [← (J.highest_bidder_iff_bid_eq_price w i g).mp (forward i g hi), sameBid i g hi]
    exact (I.highest_bidder_iff_bid_eq_price w i g).mp hi
  refine ⟨hp, fun i g => ⟨fun hi => ?_, forward i g⟩⟩
  apply (I.highest_bidder_iff_bid_eq_price w i g).mpr
  apply le_antisymm (I.bid_le_price w i g)
  rw [← hp g, ← (J.highest_bidder_iff_bid_eq_price w i g).mp hi]
  exact I.deleteEntry_bid_le a b w hw i g

private theorem strictly_wins_iff (w : I.Weights) (i : I.Agent) (g : I.Good) :
    g ∈ I.forcedGoods w i ↔ ∀ j, j ≠ i → I.bid w j g < I.bid w i g := by
  simp [forcedGoods]

private theorem unique_winner_iff (w : I.Weights) (i : I.Agent) (g : I.Good) :
    g ∈ I.forcedGoods w i ↔
      I.IsHighestBidder w i g ∧ ∀ j, j ≠ i → ¬ I.IsHighestBidder w j g := by
  rw [I.strictly_wins_iff]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j hj hmax => (h j hj).not_ge (hmax i)⟩
    by_cases hj : j = i
    · subst j; rfl
    · exact (h j hj).le
  · rintro ⟨hi, h⟩ j hj
    apply lt_of_le_of_ne (hi j)
    intro heq
    exact h j hj (fun k => heq ▸ hi k)

private theorem price_eq_bid_of_forced (w : I.Weights) (i : I.Agent) (g : I.Good)
    (hg : g ∈ I.forcedGoods w i) : I.price w g = I.bid w i g :=
  ((I.highest_bidder_iff_bid_eq_price w i g).mp ((I.unique_winner_iff w i g).mp hg).1).symm

private theorem deletion_le_greatest (a : I.Agent) (b : I.Good) (u w z : I.Weights)
    (hw : I.IsGreatestFeasible u w) (hmiss : I.bid w a b < I.price w b)
    (hz : (I.deleteEntry a b).IsFeasible u z) : z ≤ w := by
  classical
  let J := I.deleteEntry a b
  have hwf : I.IsFeasible u w := hw.1
  have hzf : J.IsFeasible u z := hz
  by_contra hn
  have hn' : ¬ ∀ i, z i ≤ w i := hn
  obtain ⟨l, hl⟩ := not_forall.mp hn'
  let r (i : I.Agent) := z i / w i
  have hr (i : I.Agent) : z i = r i * w i := (div_eq_iff (hwf.1 i).ne').mp rfl
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ r
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, I.hn⟩⟩)
  let ratio := r k
  have hmax (i : I.Agent) : r i ≤ ratio := hk i (Finset.mem_univ i)
  have hlam : 1 < ratio := (by
    change 1 < z l / w l
    exact (lt_div_iff₀ (hwf.1 l)).mpr (by simpa using lt_of_not_ge hl) : 1 < r l).trans_le (hmax l)
  have hzbound (i : I.Agent) : z i ≤ ratio * w i :=
    (hr i).trans_le (mul_le_mul_of_nonneg_right (hmax i) (hwf.1 i).le)
  -- Each losing positive bid supplies a bound on the common growth factor.
  let cutoff (p : I.Agent × I.Good) : ℝ :=
    if 0 < I.bid w p.1 p.2 ∧ I.bid w p.1 p.2 < I.price w p.2 then
      I.price w p.2 / I.bid w p.1 p.2 else ratio
  let bounds : Finset ℝ := insert ratio (Finset.univ.image cutoff)
  have hne : bounds.Nonempty := ⟨ratio, Finset.mem_insert_self _ _⟩
  let μ := bounds.min' hne
  have hμ (x : ℝ) (hx : x ∈ bounds) : μ ≤ x := Finset.min'_le _ _ hx
  have hμlam : μ ≤ ratio := hμ _ (Finset.mem_insert_self _ _)
  have hμone : 1 < μ := by
    have hm := Finset.min'_mem bounds hne
    change μ ∈ insert ratio (Finset.univ.image cutoff) at hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact h ▸ hlam
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    rw [← hp]
    dsimp [cutoff]
    split
    · rename_i hs
      exact (lt_div_iff₀ hs.1).mpr (by simpa using hs.2)
    · exact hlam
  let t : I.Weights := fun i => if r i = ratio then μ * w i else w i
  have htw (i : I.Agent) : w i ≤ t i := by
    dsimp [t]
    split
    · simpa using mul_le_mul_of_nonneg_right hμone.le (hwf.1 i).le
    · exact le_rfl
  have htpos : I.Positive t := fun i => (hwf.1 i).trans_le (htw i)
  have htcap : t ≤ u := by
    intro i
    by_cases hi : r i = ratio
    · change (if r i = ratio then μ * w i else w i) ≤ u i
      rw [ite_eq_left hi]
      exact (mul_le_mul_of_nonneg_right hμlam (hwf.1 i).le).trans
        ((by rw [hr i, hi] : ratio * w i = z i).trans_le (hzf.2.1 i))
    · exact (ite_eq_right hi : t i = w i).trans_le (hwf.2.1 i)
  have hval (i : I.Agent) (g : I.Good) : 0 ≤ I.value i g := by exact_mod_cast I.nonneg i g
  have hbidgrow (i : I.Agent) (g : I.Good) : I.bid w i g ≤ I.bid t i g :=
    mul_le_mul_of_nonneg_right (htw i) (hval i g)
  have hscaled (i : I.Agent) (g : I.Good) (hi : r i = ratio) :
      I.bid t i g = μ * I.bid w i g := by
    simp only [bid, t, hi, ite_true, mul_assoc]
  have hloser (i : I.Agent) (g : I.Good) (hi : r i = ratio)
      (hlose : I.bid w i g < I.price w g) : I.bid t i g ≤ I.price w g := by
    rw [hscaled i g hi]
    by_cases hp : 0 < I.bid w i g
    · apply (le_div_iff₀ hp).mp
      have hb : cutoff (i, g) ∈ bounds := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem cutoff (Finset.mem_univ (i, g)))
      have hguard : 0 < I.bid w i g ∧ I.bid w i g < I.price w g := ⟨hp, hlose⟩
      simpa only [cutoff, ite_eq_left hguard] using hμ _ hb
    · have hzero : I.bid w i g = 0 :=
        le_antisymm (le_of_not_gt hp) (mul_nonneg (hwf.1 i).le (hval i g))
      simpa only [hzero, mul_zero] using (I.price_nonneg w hwf.1 g)
  have hforce_max (i : I.Agent) (g : I.Good) (hi : r i = ratio)
      (hg : g ∈ I.forcedGoods t i) :
      I.IsHighestBidder w i g ∧ g ∈ J.forcedGoods z i := by
    have htwin := (I.strictly_wins_iff t i g).mp hg
    have hiwin : I.IsHighestBidder w i g := by
      by_contra H
      have hlose : I.bid w i g < I.price w g := lt_of_le_of_ne (I.bid_le_price w i g)
        (fun he => H ((I.highest_bidder_iff_bid_eq_price w i g).mpr he))
      obtain ⟨j, hj⟩ := I.exists_highest_bidder w g
      have hji : j ≠ i := fun he => H (he ▸ hj)
      have hjp := (I.highest_bidder_iff_bid_eq_price w j g).mp hj
      exact (htwin j hji).not_ge ((hloser i g hi hlose).trans (hjp ▸ hbidgrow j g))
    have hzwin : J.bid z i g = ratio * I.bid w i g := by
      unfold bid
      rw [I.deleteEntry_value_of_highest a b w hmiss i g hiwin, hr i, hi, mul_assoc]
    refine ⟨hiwin, (J.strictly_wins_iff z i g).mpr (fun j hji => ?_)⟩
    rw [hzwin]
    apply (I.deleteEntry_bid_le a b z hzf.1 j g).trans_lt
    by_cases hjlt : I.bid w j g < I.bid w i g
    · exact (mul_le_mul_of_nonneg_right (hzbound j) (hval j g)).trans_lt
        (by simpa only [bid, mul_assoc] using
          mul_lt_mul_of_pos_left hjlt (zero_lt_one.trans hlam))
    · have heq : I.bid w j g = I.bid w i g := le_antisymm (hiwin j) (le_of_not_gt hjlt)
      have hjr : r j < ratio := lt_of_le_of_ne (hmax j) (fun hj =>
        (htwin j hji).ne (by rw [hscaled j g hj, hscaled i g hi, heq]))
      have hiv : 0 < I.bid t i g :=
        (mul_nonneg (htpos j).le (hval j g) : 0 ≤ I.bid t j g).trans_lt (htwin j hji)
      have hjv : 0 < I.value j g := by
        have hbj : 0 < I.bid w j g := by
          rw [heq]
          exact pos_of_mul_pos_right (by rwa [← hscaled i g hi]) (lt_trans zero_lt_one hμone).le
        exact pos_of_mul_pos_right hbj (hwf.1 j).le
      have hweight : z j < ratio * w j :=
        (hr j).trans_lt (mul_lt_mul_of_pos_right hjr (hwf.1 j))
      calc
        I.bid z j g < (ratio * w j) * I.value j g := mul_lt_mul_of_pos_right hweight hjv
        _ = ratio * I.bid w j g := mul_assoc _ _ _
        _ = ratio * I.bid w i g := congrArg (ratio * ·) heq
  have htf : I.ForcedFeasible t := by
    intro i
    let S := I.forcedGoods t i
    by_cases hi : r i = ratio
    · have hsub : S ⊆ J.forcedGoods z i := fun g hg => (hforce_max i g hi hg).2
      calc
        I.bundlePrice t S ≤ ∑ g ∈ S, J.price z g := by
          refine Finset.sum_le_sum (fun g hg => ?_)
          have htprice := I.price_eq_bid_of_forced t i g hg
          have hsame := I.deleteEntry_value_of_highest a b w hmiss i g (hforce_max i g hi hg).1
          rw [htprice, J.price_eq_bid_of_forced z i g (hsub hg)]
          unfold bid
          rw [hsame]
          apply mul_le_mul_of_nonneg_right _ (hval i g)
          change (if r i = ratio then μ * w i else w i) ≤ z i
          rw [ite_eq_left hi, hr i, hi]
          exact mul_le_mul_of_nonneg_right hμlam (hwf.1 i).le
        _ ≤ J.bundlePrice z (J.forcedGoods z i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => J.price_nonneg z hzf.1 g)
        _ ≤ 1 := hzf.2.2 i
    · have heq (g : I.Good) : I.bid t i g = I.bid w i g := by unfold bid; rw [show t i = w i from ite_eq_right hi]
      have hsub : S ⊆ I.forcedGoods w i := fun g hg =>
        (I.strictly_wins_iff w i g).mpr (fun j hj => by
          rw [← heq g]
          exact (hbidgrow j g).trans_lt ((I.strictly_wins_iff t i g).mp hg j hj))
      calc
        I.bundlePrice t S = I.bundlePrice w S := by
          refine Finset.sum_congr rfl (fun g hg => ?_)
          rw [I.price_eq_bid_of_forced t i g hg, I.price_eq_bid_of_forced w i g (hsub hg), heq g]
        _ ≤ I.bundlePrice w (I.forcedGoods w i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => I.price_nonneg w hwf.1 g)
        _ ≤ 1 := hwf.2.2 i
  have ht_le : t ≤ w := hw.2 (show I.IsFeasible u t from ⟨htpos, htcap, htf⟩)
  have htk : t k = μ * w k := ite_eq_left rfl
  exact (ht_le k).not_gt (by rw [htk]; simpa using mul_lt_mul_of_pos_right hμone (hwf.1 k))

/-- Zeroing a missed entry preserves the greatest feasible weights and their entire support. -/
theorem deleteEntry_greatest (a : I.Agent) (b : I.Good) (u w : I.Weights)
    (hw : I.IsGreatestFeasible u w) (hmiss : I.bid w a b < I.price w b) :
    let J := I.deleteEntry a b
    J.IsGreatestFeasible u w ∧
      (∀ g, J.price w g = I.price w g) ∧
      (∀ i g, J.IsHighestBidder w i g ↔ I.IsHighestBidder w i g) ∧
      (J.Covers w ↔ I.Covers w) := by
  let J := I.deleteEntry a b
  have hwf : I.IsFeasible u w := hw.1
  obtain ⟨hp, hh⟩ := I.deleteEntry_same_highest a b w hwf.1 hmiss
  have hbundle (S : Finset I.Good) : J.bundlePrice w S = I.bundlePrice w S := by
    exact Finset.sum_congr rfl (fun g _ => hp g)
  have hforced (i : I.Agent) : J.forcedGoods w i = I.forcedGoods w i := by
    ext g
    rw [J.unique_winner_iff, I.unique_winner_iff]
    constructor <;> rintro ⟨hi, hn⟩
    · exact ⟨(hh i g).mp hi, fun j hj hjwin => hn j hj ((hh j g).mpr hjwin)⟩
    · exact ⟨(hh i g).mpr hi, fun j hj hjwin => hn j hj ((hh j g).mp hjwin)⟩
  have hfeas : J.IsFeasible u w := by
    refine ⟨hwf.1, hwf.2.1, fun i => ?_⟩
    rw [hforced i, hbundle]
    exact hwf.2.2 i
  refine ⟨⟨hfeas, fun z hz => I.deletion_le_greatest a b u w z hw hmiss hz⟩, hp, hh, ?_⟩
  constructor <;> rintro ⟨A, hA, hl⟩ <;> refine ⟨A, ?_, ?_⟩
  · exact fun g => (hh (A g) g).1 (hA g)
  · intro i
    rw [← hbundle]
    exact hl i
  · exact fun g => (hh (A g) g).2 (hA g)
  · intro i
    rw [hbundle]
    exact hl i

theorem deleteEntry_positive_columns (a : I.Agent) (b : I.Good) (w : I.Weights)
    (hw : I.Positive w) (hmiss : I.bid w a b < I.price w b)
    (hcols : ∀ g, ∃ i, 0 < I.value i g) :
    ∀ g, ∃ i, 0 < (I.deleteEntry a b).value i g := by
  intro g
  obtain ⟨j, hj⟩ := hcols g
  obtain ⟨i, hi⟩ := I.exists_highest_bidder w g
  refine ⟨i, ?_⟩
  rw [I.deleteEntry_value_of_highest a b w hmiss i g hi]
  exact pos_of_mul_pos_right ((mul_pos (hw j) hj).trans_le (hi j)) (hw i).le

theorem deleteEntry_private_value (a : I.Agent) (b : I.Good) (w : I.Weights)
    (hw : I.Positive w) (hmiss : I.bid w a b < I.price w b)
    (i : I.Agent) (g : I.Good) (hval : 0 < I.value i g)
    (hprivate : ∀ j, j ≠ i → I.value j g = 0) :
    (I.deleteEntry a b).value i g = I.value i g ∧
      ∀ j, j ≠ i → (I.deleteEntry a b).value j g = 0 := by
  have hi : I.IsHighestBidder w i g := by
    intro j
    by_cases hj : j = i
    · subst j; exact le_rfl
    · unfold bid
      rw [hprivate j hj, mul_zero]
      exact (mul_pos (hw i) hval).le
  refine ⟨I.deleteEntry_value_of_highest a b w hmiss i g hi, fun j hj => ?_⟩
  rw [I.deleteEntry_value, hprivate j hj, ite_self]

theorem greatest_weights_deleteEntry (a : I.Agent) (b : I.Good) (u : I.Weights)
    (hu : I.Positive u) (hcover : I.Covers u) :
    ∃ w, I.IsGreatestFeasible u w ∧
      (I.bid w a b < I.price w b →
        let J := I.deleteEntry a b
        J.IsGreatestFeasible u w ∧ J.Covers w ∧
          (∀ g, J.price w g = I.price w g) ∧
          (∀ z : J.Weights, J.Positive z →
            (J.IsFeasible u z ↔ z ≤ u ∧ ∀ i, z i ≤ J.threshold z i))) := by
  obtain ⟨w, hw, hc, _⟩ := I.greatest_weights u hu hcover
  refine ⟨w, hw, fun hmiss => ?_⟩
  let J := I.deleteEntry a b
  obtain ⟨hmax, hp, _, hceq⟩ := I.deleteEntry_greatest a b u w hw hmiss
  have hcJ : J.Covers w := hceq.mpr hc
  have hposw : J.Positive w := (show J.IsFeasible u w from hmax.1).1
  have hrow (i : J.Agent) : J.PositiveRow i := J.cover_positiveRow w hposw hcJ i
  refine ⟨hmax, hcJ, hp, fun z hz => ⟨fun hz' => ?_, fun h => ?_⟩⟩
  · exact ⟨hz'.2.1, fun i => (J.forced_spending_le_one_iff z i hz (hrow i)).1 (hz'.2.2 i)⟩
  · exact ⟨hz, h.1, fun i => (J.forced_spending_le_one_iff z i hz (hrow i)).2 (h.2 i)⟩

end EF1FPO.Instance
