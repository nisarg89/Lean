import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferencePrice

/-!
# Upper-reference anchor price in the explicit threshold market

The upper-reference analogue of the compiled upper-reference anchor proof.
It derives the nominal lower bound `U/2 ≤ r_U(1+(U/2)ε)` directly from the
actual upper-anchor rows and supply count. The corresponding upper revenue
bound and cross-reference ordering are separate modules.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- An upper-reference good group has positive supply in the named market. -/
theorem upperReferenceGoodSet_nonempty (v : Fin n) :
    (s.upperReferenceGoodSet G v).Nonempty := by
  have hkBound := s.k_lower
  have hk : 0 < s.k := by omega
  have hr := s.r_positive
  have hcount :
      0 < s.upperReferenceGoods (G.outNeighbors v).card := by
    unfold upperReferenceGoods
    positivity
  apply Finset.card_pos.mp
  rwa [s.upperReferenceGoodSet_card G v]

/-- The named upper-reference anchor/supply ratio is exactly
a·U with a=1/2, as in the manuscript's Claim 1. This is the sharper
numerical input for the eventual a·U-O(ε) reference bound. -/
theorem upperReference_nominalRatio (o : ℕ) :
    (s.upperAnchors o : ℝ) =
      ((s.upperEndpoint : ℝ) / 2) *
        (s.upperReferenceGoods o : ℝ) := by
  have hkBound := s.k_lower
  have hkNat : 0 < s.k := by omega
  have hk : (s.k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hkNat)
  have hsub : 10000 ≤ 160000 * s.k := by omega
  unfold upperAnchors upperReferenceGoods upperEndpoint
  push_cast [Nat.cast_sub hsub]
  field_simp [hk] <;> ring

/-- An upper-reference anchor group is nonempty. -/
theorem upperAnchorSet_nonempty (v : Fin n) :
    (s.upperAnchorSet G v).Nonempty := by
  apply Finset.card_pos.mp
  rw [s.upperAnchorSet_card G v]
  exact s.upperAnchors_pos (G.outNeighbors v).card

/-- Every buyer in the named upper-anchor group has the exact indicator
utility row required by the anchor-demand price lemma. -/
theorem upperAnchorFin_indicator (hG : G.IsAdmissible)
    (v : Fin n)
    (i : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.upperAnchorSet G v))
    (g : Fin (s.marketSize G)) :
    s.marketValueFin G hG i g =
      if g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v)
      then 1 else 0 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.upperAnchorSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hu := s.upperAnchorUtility_namedIndicator G v a
    ((s.goodEquivFin G hG).symm g)
  change
    (s.marketUtility G ((s.buyerEquivFin G).symm i)
      ((s.goodEquivFin G hG).symm g) : ℝ) =
      if g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v)
      then 1 else 0
  rw [← ha]
  have huR := congrArg (fun q : ℚ => (q : ℝ)) hu
  by_cases hg : g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  · have hg' := (s.mem_goodSetFin_iff G hG
      (s.upperReferenceGoodSet G v) g).mp hg
    simpa [hg, hg'] using huR
  · have hg' : (s.goodEquivFin G hG).symm g ∉
        s.upperReferenceGoodSet G v := by
      intro hmem
      exact hg ((s.mem_goodSetFin_iff G hG
        (s.upperReferenceGoodSet G v) g).mpr hmem)
    simpa [hg, hg'] using huR

/-- The actual reference group has price at least 4/3 at a restricted
approximate HZ answer, once its identical goods have a common price.
Group-minimum equalization supplies this common-price premise. -/
theorem upperReferencePrice_ge_fourThird_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : ε ≤ 1 / 12)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v), p g = r) :
    (4 / 3 : ℝ) ≤ r := by
  classical
  let I := s.buyerSetFin G (s.upperAnchorSet G v)
  let H := s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.buyerSetFin_card G (s.upperAnchorSet G v)]
    exact Finset.card_pos.mpr (s.upperAnchorSet_nonempty G v)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.upperReferenceGoodSet G v)]
    exact Finset.card_pos.mpr (s.upperReferenceGoodSet_nonempty G v)
  have hratio : 3 * H.card ≤ 2 * I.card := by
    rw [s.goodSetFin_card G hG (s.upperReferenceGoodSet G v),
      s.buyerSetFin_card G (s.upperAnchorSet G v),
      s.upperReferenceGoodSet_card G v, s.upperAnchorSet_card G v]
    exact s.upperReferenceGoods_three_le_two_anchors
      (G.outNeighbors v).card
  have hrow : ∀ i ∈ I, ∀ g : Fin (s.marketSize G),
      s.marketValueFin G hG i g = if g ∈ H then 1 else 0 := by
    intro i hi g
    exact s.upperAnchorFin_indicator G hG v i hi g
  exact hzReferencePrice_ge_fourThird_of_anchors ε r hε
    (s.marketValueFin G hG) x p hHZ I H hI hH hprice hrow hratio


/-- The exact anchor/supply ratio improves the coarse price floor to
a division-free nominal lower bound aU ≤ r(1+aU·ε). This is the quantitative
form of the upper-reference lower side of Claim 1 before choosing an
explicit additive error constant. -/
theorem upperReferencePrice_nominalLower_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : ε ≤ 1 / 12)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v), p g = r) :
    ((s.upperEndpoint : ℝ) / 2) ≤
      r * (1 + ((s.upperEndpoint : ℝ) / 2) * ε) := by
  classical
  let I := s.buyerSetFin G (s.upperAnchorSet G v)
  let H := s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.upperReferenceGoodSet G v)]
    exact Finset.card_pos.mpr (s.upperReferenceGoodSet_nonempty G v)
  have hSpos : (0 : ℝ) < H.card := by
    exact_mod_cast Finset.card_pos.mpr hH
  have hrow : ∀ i ∈ I, ∀ g : Fin (s.marketSize G),
      s.marketValueFin G hG i g = if g ∈ H then 1 else 0 := by
    intro i hi g
    exact s.upperAnchorFin_indicator G hG v i hi g
  have hcross : ∀ i ∈ I,
      crossValue (s.marketValueFin G hG) x i i =
        bundleMass x H i := by
    intro i hi
    change (∑ g : Fin (s.marketSize G),
      x i g * s.marketValueFin G hG i g) = bundleMass x H i
    simpa only [hrow i hi] using sum_indicator_eq_bundleMass x H i
  have hr : 1 < r := by
    have hfour := s.upperReferencePrice_ge_fourThird_of_uniform
      G hG v ε r hε x p hHZ hprice
    linarith
  have hbenchmark := hzReferenceAnchor_budgetBenchmark r hr
    (s.marketValueFin G hG) p I H hH hprice hHZ.2.2.1 hrow
  have hraw := hzReferenceAnchor_lower_raw ε r (by linarith)
    (s.marketValueFin G hG) x p hHZ I H hcross hbenchmark
  have hratio :
      (I.card : ℝ) =
        ((s.upperEndpoint : ℝ) / 2) * (H.card : ℝ) := by
    rw [s.buyerSetFin_card G (s.upperAnchorSet G v),
      s.goodSetFin_card G hG (s.upperReferenceGoodSet G v),
      s.upperAnchorSet_card G v, s.upperReferenceGoodSet_card G v]
    exact s.upperReference_nominalRatio (G.outNeighbors v).card
  rw [hratio] at hraw
  have hmul :
      (H.card : ℝ) * ((s.upperEndpoint : ℝ) / 2) ≤
        (H.card : ℝ) *
          (r * (1 + ((s.upperEndpoint : ℝ) / 2) * ε)) := by
    nlinarith [hraw]
  exact le_of_mul_le_mul_left hmul hSpos

end ThresholdMarketScale
end FairDivision.FE.Hardness
