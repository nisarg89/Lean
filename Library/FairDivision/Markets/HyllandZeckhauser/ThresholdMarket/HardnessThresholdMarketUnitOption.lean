import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRational

/-!
# Every threshold-market buyer has a unit-valued option

The six buyer roles each have an explicit nonempty good group valued one:
lower and floor buyers use a middle good, upper and wire buyers a high good,
and anchor buyers their respective reference group. This discharges the
unit-option premise of the restricted-HZ source promise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

private theorem middleGoods_pos (hG : G.IsAdmissible) (v : Fin n) :
    0 < s.middleGoods (G.outNeighbors v).card := by
  have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
  have hk : 28032 ≤ s.k * (G.outNeighbors v).card := by
    exact s.k_lower.trans (by
      simpa using Nat.mul_le_mul_left s.k ho)
  unfold middleGoods
  simp only [Nat.mul_assoc]
  omega

private theorem floorReferenceGoods_pos (o : ℕ) :
    0 < s.floorReferenceGoods o := by
  have hk : 0 < s.k := by
    have h := s.k_lower
    omega
  have hr := s.r_positive
  unfold floorReferenceGoods
  positivity

private theorem upperReferenceGoods_pos (o : ℕ) :
    0 < s.upperReferenceGoods o := by
  have hk : 0 < s.k := by
    have h := s.k_lower
    omega
  have hr := s.r_positive
  unfold upperReferenceGoods
  positivity

/-- A role-by-role unit-valued good in the tagged source market. -/
theorem marketUtility_exists_one (hG : G.IsAdmissible)
    (b : s.ListedBuyer G) :
    ∃ g : s.MarketGood G, s.marketUtility G b g = 1 := by
  classical
  cases hrole : s.buyerRole G b with
  | lower v =>
      let g : s.MarketGood G := .inl ⟨v, .inr (.inl
        ⟨0, s.middleGoods_pos G hG v⟩)⟩
      refine ⟨g, ?_⟩
      simp [marketUtility, hrole, goodRole, g]
  | upper v =>
      let g : s.MarketGood G := .inl ⟨v, .inr (.inr (.inl
        ⟨0, by simp [highGoods]⟩))⟩
      refine ⟨g, ?_⟩
      simp [marketUtility, hrole, goodRole, g, highGoods]
  | floor v =>
      let g : s.MarketGood G := .inl ⟨v, .inr (.inl
        ⟨0, s.middleGoods_pos G hG v⟩)⟩
      refine ⟨g, ?_⟩
      simp [marketUtility, hrole, goodRole, g]
  | wire source target =>
      let g : s.MarketGood G := .inl ⟨target, .inr (.inr (.inl
        ⟨0, by simp [highGoods]⟩))⟩
      refine ⟨g, ?_⟩
      simp [marketUtility, hrole, goodRole, g, highGoods]
  | floorAnchor v =>
      let g : s.MarketGood G := .inl ⟨v, .inr (.inr (.inr (.inl
        ⟨0, s.floorReferenceGoods_pos
          (G.outNeighbors v).card⟩)))⟩
      refine ⟨g, ?_⟩
      simp [marketUtility, hrole, goodRole, g]
  | upperAnchor v =>
      let g : s.MarketGood G := .inl ⟨v, .inr (.inr (.inr (.inr
        ⟨0, s.upperReferenceGoods_pos
          (G.outNeighbors v).card⟩)))⟩
      refine ⟨g, ?_⟩
      simp [marketUtility, hrole, goodRole, g]

/-- The square rational table gives each numbered buyer a unit-valued good. -/
theorem marketValueFinRat_unit_option (hG : G.IsAdmissible) :
    ∀ i : Fin (s.marketSize G),
      ∃ g : Fin (s.marketSize G),
        s.marketValueFinRat G hG i g = 1 := by
  intro i
  obtain ⟨g, hg⟩ := s.marketUtility_exists_one G hG
    ((s.buyerEquivFin G).symm i)
  refine ⟨(s.goodEquivFin G hG) g, ?_⟩
  simpa [marketValueFinRat] using hg

/-- The actual rational threshold market satisfies every condition of the
special restricted-HZ input promise. -/
theorem marketValueFinRat_sourcePromise_complete
    (hG : G.IsAdmissible) :
    RestrictedHZThreeValuePromise (s.marketValueFinRat G hG) := by
  exact s.marketValueFinRat_sourcePromise G hG
    (s.marketValueFinRat_unit_option G hG)

end ThresholdMarketScale
end FairDivision.FE.Hardness
