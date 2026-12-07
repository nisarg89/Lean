import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferencePrice
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZReferenceRevenue

/-!
# Floor-reference approvers and revenue in the threshold market

This is the upper side of Claim 1 in the manuscript's local HZ decoder.
Only the floor buyers and their floor-reference anchors value this good group.
Restricted HZ therefore makes all other spending on the group exactly zero.
The result is an explicit upper bound involving the constructed populations,
not an abstract approver-count premise. The focused audit compiles with
only the standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The named floor-buyer set is exactly one buyer-role fiber. -/
theorem mem_floorBuyerSet_iff_buyerRole (v : Fin n)
    (b : s.ListedBuyer G) :
    b ∈ s.floorBuyerSet G v ↔ s.buyerRole G b = .floor v := by
  classical
  constructor
  · intro hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    rfl
  · intro hrole
    rcases b with ⟨u, t⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · have huv : u = v := by simpa [buyerRole] using hrole
      subst u
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    · simp [buyerRole] at hrole

/-- The named floor-anchor set is exactly its buyer-role fiber. -/
theorem mem_floorAnchorSet_iff_buyerRole (v : Fin n)
    (b : s.ListedBuyer G) :
    b ∈ s.floorAnchorSet G v ↔ s.buyerRole G b = .floorAnchor v := by
  classical
  constructor
  · intro hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    rfl
  · intro hrole
    rcases b with ⟨u, t⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · have huv : u = v := by simpa [buyerRole] using hrole
      subst u
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    · simp [buyerRole] at hrole

/-- A buyer with nonzero utility for a floor-reference good is one of the
two populations that the manuscript charges to that reference group. -/
theorem floorReference_approver_only (v : Fin n)
    (b : s.ListedBuyer G) (g : s.MarketGood G)
    (hg : g ∈ s.floorReferenceGoodSet G v)
    (hu : s.marketUtility G b g ≠ 0) :
    b ∈ s.floorBuyerSet G v ∪ s.floorAnchorSet G v := by
  have hgood := (s.mem_floorReferenceGoodSet_iff_goodRole G v g).mp hg
  cases hrole : s.buyerRole G b with
  | lower u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | upper u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | floor u =>
      have huv : u = v := by
        by_contra hne
        have hz : s.marketUtility G b g = 0 := by
          have hne' : v ≠ u := Ne.symm hne
          simp [marketUtility, hrole, hgood, hne, hne']
        exact hu hz
      exact Finset.mem_union.mpr
        (Or.inl ((s.mem_floorBuyerSet_iff_buyerRole G v b).mpr (huv ▸ hrole)))
  | wire u w =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | floorAnchor u =>
      have huv : u = v := by
        by_contra hne
        have hz : s.marketUtility G b g = 0 := by
          have hne' : v ≠ u := Ne.symm hne
          simp [marketUtility, hrole, hgood, hne, hne']
        exact hu hz
      exact Finset.mem_union.mpr
        (Or.inr ((s.mem_floorAnchorSet_iff_buyerRole G v b).mpr (huv ▸ hrole)))
  | upperAnchor u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim

/-- Actual floor-reference group revenue is bounded by its exact named
approver populations. The zero unapproved-spending property is supplied
by restricted HZ, so no external expenditure error appears. -/
theorem floorReference_revenue_le_namedBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r) :
    ((s.floorReferenceGoods (G.outNeighbors v).card : ℕ) : ℝ) * r ≤
      (((s.floorBuyers (G.outNeighbors v).card : ℕ) : ℝ) +
        ((s.floorAnchors (G.outNeighbors v).card : ℕ) : ℝ)) *
          (1 + ε) := by
  classical
  let H := s.goodSetFin G hG (s.floorReferenceGoodSet G v)
  let J := s.buyerSetFin G
    (s.floorBuyerSet G v ∪ s.floorAnchorSet G v)
  have hzero : ∀ i ∉ J, ∀ g ∈ H,
      s.marketValueFin G hG i g = 0 := by
    intro i hi g hg
    have hg' := (s.mem_goodSetFin_iff G hG
      (s.floorReferenceGoodSet G v) g).mp hg
    have hi' : (s.buyerEquivFin G).symm i ∉
        s.floorBuyerSet G v ∪ s.floorAnchorSet G v := by
      intro hmem
      exact hi ((s.mem_buyerSetFin_iff G
        (s.floorBuyerSet G v ∪ s.floorAnchorSet G v) i).mpr hmem)
    have hz : s.marketUtility G ((s.buyerEquivFin G).symm i)
        ((s.goodEquivFin G hG).symm g) = 0 := by
      by_contra hnonzero
      exact hi' (s.floorReference_approver_only G v _ _ hg' hnonzero)
    change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
      ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 0
    exact_mod_cast hz
  have hraw := hzUniformGroup_revenue_le_approverBudgets ε r
    (s.marketValueFin G hG) x p hHZ H J hprice hzero
  have hcard : J.card ≤
      s.floorBuyers (G.outNeighbors v).card +
        s.floorAnchors (G.outNeighbors v).card := by
    dsimp [J]
    rw [s.buyerSetFin_card G]
    calc
      (s.floorBuyerSet G v ∪ s.floorAnchorSet G v).card ≤
          (s.floorBuyerSet G v).card +
            (s.floorAnchorSet G v).card :=
        Finset.card_union_le _ _
      _ = _ := by rw [s.floorBuyerSet_card G v,
        s.floorAnchorSet_card G v]
  have hcardR : (J.card : ℝ) ≤
      (s.floorBuyers (G.outNeighbors v).card : ℝ) +
        (s.floorAnchors (G.outNeighbors v).card : ℝ) := by
    exact_mod_cast hcard
  have hcount : H.card = s.floorReferenceGoods
      (G.outNeighbors v).card := by
    simpa [H] using (s.goodSetFin_card G hG
      (s.floorReferenceGoodSet G v)).trans
        (s.floorReferenceGoodSet_card G v)
  rw [hcount] at hraw
  have hmul := mul_le_mul_of_nonneg_right hcardR (by linarith : 0 ≤ 1 + ε)
  exact hraw.trans hmul


/-- The one-extra-floor-buyer surcharge is exactly half the manuscript's
reference tolerance times the reference supply. This turns the raw revenue
inequality into an explicit numerical interval without an unspecified O-term. -/
theorem floorReference_surchargeRatio (o : ℕ) :
    (s.floorBuyers o : ℝ) + 1 =
      (((s.referenceTolerance : ℚ) : ℝ) / 2) *
        (s.floorReferenceGoods o : ℝ) := by
  have hkNat : 0 < s.k := by
    have hkBound := s.k_lower
    omega
  have hk : (s.k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hkNat)
  have hr : (s.r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt s.r_positive)
  unfold referenceTolerance floorReferenceGoods
  push_cast
  field_simp [hk, hr]
  ring

/-- Manuscript Claim 1, floor-reference upper interval before absorbing
its `epsilon` factor into the stated small-error constant. Restricted HZ
makes the source paper's unapproved-expenditure term vanish exactly. -/
theorem floorReferencePrice_nominalUpper_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r) :
    r ≤ (((s.lowerEndpoint : ℚ) : ℝ) +
      ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (1 + ε) := by
  let o := (G.outNeighbors v).card
  let S := s.floorReferenceGoods o
  let F := s.floorBuyers o
  let A := s.floorAnchors o
  have hS : 0 < (S : ℝ) := by
    have hnonempty := s.floorReferenceGoodSet_nonempty G v
    have hcard : 0 < S := by
      simpa only [s.floorReferenceGoodSet_card G v] using
        (Finset.card_pos.mpr hnonempty)
    exact_mod_cast hcard
  have hratio := s.floorReference_nominalRatio o
  have hsurcharge := s.floorReference_surchargeRatio o
  have hraw := s.floorReference_revenue_le_namedBudgets G hG v
    ε r hε x p hHZ hprice
  have hF : (F : ℝ) ≤
      (((s.referenceTolerance : ℚ) : ℝ) / 2) * (S : ℝ) := by
    dsimp [F, S]
    linarith [hsurcharge]
  have hsum : (F : ℝ) + (A : ℝ) ≤
      (((s.lowerEndpoint : ℚ) : ℝ) +
        ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (S : ℝ) := by
    dsimp [A, S]
    rw [hratio]
    nlinarith [hF]
  have hmul := mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ 1 + ε)
  have hscaled : (S : ℝ) * r ≤
      (S : ℝ) *
        ((((s.lowerEndpoint : ℚ) : ℝ) +
          ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (1 + ε)) := by
    dsimp [S, F, A] at hraw hmul ⊢
    nlinarith [hraw, hmul]
  exact le_of_mul_le_mul_left hscaled hS


/-- Apply the explicit upper interval to the actual restricted-HZ answer
after equalizing prices within utility-identical good groups. -/
theorem floorReferenceGroup_minPrice_nominalUpper
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    ∃ r : ℝ,
      (∀ g ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v),
        hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p g = r) ∧
      r ≤ (((s.lowerEndpoint : ℚ) : ℝ) +
        ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (1 + ε) := by
  let q := hzGroupMinimumPrice (s.marketGoodGroupTag G hG) p
  have hHZ' : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x q :=
    s.restrictedHZ_of_marketGroupMinimumPrice G hG ε x p hHZ
  obtain ⟨r, hprice⟩ := s.floorReferenceGroup_minPrice_uniform G hG v p
  refine ⟨r, hprice, ?_⟩
  exact s.floorReferencePrice_nominalUpper_of_uniform
    G hG v ε r hε x q hHZ' hprice

end ThresholdMarketScale
end FairDivision.FE.Hardness
