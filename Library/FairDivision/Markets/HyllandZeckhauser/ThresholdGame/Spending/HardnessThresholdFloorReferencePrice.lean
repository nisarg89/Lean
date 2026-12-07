import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNamedUtility
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSetTransport
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZUtilityGap
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketGroupPrice

/-!
# Floor-reference price in the explicit threshold market

This specializes the source paper's first local price comparison to the
actual floor-reference anchor and good groups. The generic HZ anchor lemma
already proves the price inequality; the work here identifies its sets and
utility rows in the constructed square market. The later local decoder
still needs the low/middle/high target comparisons, wire-payment estimates,
and explicit small-error parameter conditions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A floor-reference good group has positive supply in the named market. -/
theorem floorReferenceGoodSet_nonempty (v : Fin n) :
    (s.floorReferenceGoodSet G v).Nonempty := by
  have hkBound := s.k_lower
  have hk : 0 < s.k := by omega
  have hr := s.r_positive
  have hcount :
      0 < s.floorReferenceGoods (G.outNeighbors v).card := by
    unfold floorReferenceGoods
    positivity
  apply Finset.card_pos.mp
  rwa [s.floorReferenceGoodSet_card G v]

/-- The named floor-reference anchor/supply ratio is exactly
a·L with a=1/2, as in the manuscript's Claim 1. This is the sharper
numerical input for the eventual a·L-O(ε) reference bound. -/
theorem floorReference_nominalRatio (o : ℕ) :
    (s.floorAnchors o : ℝ) =
      ((s.lowerEndpoint : ℝ) / 2) *
        (s.floorReferenceGoods o : ℝ) := by
  have hkBound := s.k_lower
  have hkNat : 0 < s.k := by omega
  have hk : (s.k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hkNat)
  have hsub : 30000 ≤ 160000 * s.k := by omega
  unfold floorAnchors floorReferenceGoods lowerEndpoint
  push_cast [Nat.cast_sub hsub]
  field_simp [hk] <;> ring

/-- A floor-reference anchor group is nonempty. -/
theorem floorAnchorSet_nonempty (v : Fin n) :
    (s.floorAnchorSet G v).Nonempty := by
  apply Finset.card_pos.mp
  rw [s.floorAnchorSet_card G v]
  exact s.floorAnchors_pos (G.outNeighbors v).card

/-- Every buyer in the named floor-anchor group has the exact indicator
utility row required by the anchor-demand price lemma. -/
theorem floorAnchorFin_indicator (hG : G.IsAdmissible)
    (v : Fin n)
    (i : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorAnchorSet G v))
    (g : Fin (s.marketSize G)) :
    s.marketValueFin G hG i g =
      if g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v)
      then 1 else 0 := by
  classical
  have hi' := (s.mem_buyerSetFin_iff G (s.floorAnchorSet G v) i).mp hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi'
  have hu := s.floorAnchorUtility_namedIndicator G v a
    ((s.goodEquivFin G hG).symm g)
  change
    (s.marketUtility G ((s.buyerEquivFin G).symm i)
      ((s.goodEquivFin G hG).symm g) : ℝ) =
      if g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v)
      then 1 else 0
  rw [← ha]
  have huR := congrArg (fun q : ℚ => (q : ℝ)) hu
  by_cases hg : g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v)
  · have hg' := (s.mem_goodSetFin_iff G hG
      (s.floorReferenceGoodSet G v) g).mp hg
    simpa [hg, hg'] using huR
  · have hg' : (s.goodEquivFin G hG).symm g ∉
        s.floorReferenceGoodSet G v := by
      intro hmem
      exact hg ((s.mem_goodSetFin_iff G hG
        (s.floorReferenceGoodSet G v) g).mpr hmem)
    simpa [hg, hg'] using huR

/-- The actual reference group has price at least 4/3 at a restricted
approximate HZ answer, once its identical goods have a common price.
Group-minimum equalization supplies this common-price premise. -/
theorem floorReferencePrice_ge_fourThird_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : ε ≤ 1 / 12)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v), p g = r) :
    (4 / 3 : ℝ) ≤ r := by
  classical
  let I := s.buyerSetFin G (s.floorAnchorSet G v)
  let H := s.goodSetFin G hG (s.floorReferenceGoodSet G v)
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.buyerSetFin_card G (s.floorAnchorSet G v)]
    exact Finset.card_pos.mpr (s.floorAnchorSet_nonempty G v)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.floorReferenceGoodSet G v)]
    exact Finset.card_pos.mpr (s.floorReferenceGoodSet_nonempty G v)
  have hratio : 3 * H.card ≤ 2 * I.card := by
    rw [s.goodSetFin_card G hG (s.floorReferenceGoodSet G v),
      s.buyerSetFin_card G (s.floorAnchorSet G v),
      s.floorReferenceGoodSet_card G v, s.floorAnchorSet_card G v]
    exact s.floorReferenceGoods_three_le_two_anchors
      (G.outNeighbors v).card
  have hrow : ∀ i ∈ I, ∀ g : Fin (s.marketSize G),
      s.marketValueFin G hG i g = if g ∈ H then 1 else 0 := by
    intro i hi g
    exact s.floorAnchorFin_indicator G hG v i hi g
  exact hzReferencePrice_ge_fourThird_of_anchors ε r hε
    (s.marketValueFin G hG) x p hHZ I H hI hH hprice hrow hratio


/-- The exact anchor/supply ratio improves the coarse price floor to
a division-free nominal lower bound aL ≤ r(1+aL·ε). This is the quantitative
form of the floor-reference lower side of Claim 1 before choosing an
explicit additive error constant. -/
theorem floorReferencePrice_nominalLower_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : ε ≤ 1 / 12)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v), p g = r) :
    ((s.lowerEndpoint : ℝ) / 2) ≤
      r * (1 + ((s.lowerEndpoint : ℝ) / 2) * ε) := by
  classical
  let I := s.buyerSetFin G (s.floorAnchorSet G v)
  let H := s.goodSetFin G hG (s.floorReferenceGoodSet G v)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.floorReferenceGoodSet G v)]
    exact Finset.card_pos.mpr (s.floorReferenceGoodSet_nonempty G v)
  have hSpos : (0 : ℝ) < H.card := by
    exact_mod_cast Finset.card_pos.mpr hH
  have hrow : ∀ i ∈ I, ∀ g : Fin (s.marketSize G),
      s.marketValueFin G hG i g = if g ∈ H then 1 else 0 := by
    intro i hi g
    exact s.floorAnchorFin_indicator G hG v i hi g
  have hcross : ∀ i ∈ I,
      crossValue (s.marketValueFin G hG) x i i =
        bundleMass x H i := by
    intro i hi
    change (∑ g : Fin (s.marketSize G),
      x i g * s.marketValueFin G hG i g) = bundleMass x H i
    simpa only [hrow i hi] using sum_indicator_eq_bundleMass x H i
  have hr : 1 < r := by
    have hfour := s.floorReferencePrice_ge_fourThird_of_uniform
      G hG v ε r hε x p hHZ hprice
    linarith
  have hbenchmark := hzReferenceAnchor_budgetBenchmark r hr
    (s.marketValueFin G hG) p I H hH hprice hHZ.2.2.1 hrow
  have hraw := hzReferenceAnchor_lower_raw ε r (by linarith)
    (s.marketValueFin G hG) x p hHZ I H hcross hbenchmark
  have hratio :
      (I.card : ℝ) =
        ((s.lowerEndpoint : ℝ) / 2) * (H.card : ℝ) := by
    rw [s.buyerSetFin_card G (s.floorAnchorSet G v),
      s.goodSetFin_card G hG (s.floorReferenceGoodSet G v),
      s.floorAnchorSet_card G v, s.floorReferenceGoodSet_card G v]
    exact s.floorReference_nominalRatio (G.outNeighbors v).card
  rw [hratio] at hraw
  have hmul :
      (H.card : ℝ) * ((s.lowerEndpoint : ℝ) / 2) ≤
        (H.card : ℝ) *
          (r * (1 + ((s.lowerEndpoint : ℝ) / 2) * ε)) := by
    nlinarith [hraw]
  exact le_of_mul_le_mul_left hmul hSpos

/-- Minimum-price equalization makes every good in the named floor
reference group have one common price. -/
theorem floorReferenceGroup_minPrice_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (p : Fin (s.marketSize G) → ℝ) :
    ∃ r : ℝ, ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v),
      hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = r := by
  classical
  let H := s.goodSetFin G hG (s.floorReferenceGoodSet G v)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    rw [s.goodSetFin_card G hG (s.floorReferenceGoodSet G v)]
    exact Finset.card_pos.mpr (s.floorReferenceGoodSet_nonempty G v)
  obtain ⟨g₀, hg₀⟩ := hH
  let q := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  refine ⟨q g₀, ?_⟩
  intro g hg
  have hrole (t : Fin (s.marketSize G)) (ht : t ∈ H) :
      s.marketGoodGroupTag G hG t = .floorReference v := by
    unfold marketGoodGroupTag
    exact (s.mem_floorReferenceGoodSet_iff_goodRole G v
      ((s.goodEquivFin G hG).symm t)).mp
      ((s.mem_goodSetFin_iff G hG
        (s.floorReferenceGoodSet G v) t).mp ht)
  exact hzGroupMinimumPrice_eq_of_tag
    (s.marketGoodGroupTag G hG) p g g₀
    ((hrole g hg).trans (hrole g₀ hg₀).symm)

/-- At a restricted HZ answer, the equalized floor-reference group has
a common price at least 4/3. This is the first unconditional price fact
for the constructed local decoder under an explicit small-error condition. -/
theorem floorReferenceGroup_minPrice_ge_fourThird
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : ε ≤ 1 / 12)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ r : ℝ,
      (∀ g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v),
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = r) ∧
      (4 / 3 : ℝ) ≤ r := by
  let q := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  have hHZ' : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x q :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  obtain ⟨r, hprice⟩ := s.floorReferenceGroup_minPrice_uniform G hG v p
  refine ⟨r, hprice, ?_⟩
  exact s.floorReferencePrice_ge_fourThird_of_uniform
    G hG v ε r hε x q hHZ' hprice


/-- The named equalized floor-reference price satisfies the manuscript's
nominal lower estimate for every restricted approximate equilibrium. -/
theorem floorReferenceGroup_minPrice_nominalLower
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : ε ≤ 1 / 12)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ r : ℝ,
      (∀ g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v),
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = r) ∧
      ((s.lowerEndpoint : ℝ) / 2) ≤
        r * (1 + ((s.lowerEndpoint : ℝ) / 2) * ε) := by
  let q := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  have hHZ' : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x q :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  obtain ⟨r, hprice⟩ := s.floorReferenceGroup_minPrice_uniform G hG v p
  refine ⟨r, hprice, ?_⟩
  exact s.floorReferencePrice_nominalLower_of_uniform
    G hG v ε r hε x q hHZ' hprice

end ThresholdMarketScale
end FairDivision.FE.Hardness
