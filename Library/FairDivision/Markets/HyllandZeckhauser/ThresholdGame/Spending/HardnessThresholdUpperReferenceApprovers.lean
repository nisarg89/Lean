import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferenceRevenue

/-!
# Actual upper-reference approvers

This discharges the pointwise approver premise of the upper-reference revenue
bound for the constructed threshold market. Restricted HZ then makes all
other spending on these goods exactly zero.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The named upper buyers form exactly one buyer-role fiber. -/
theorem mem_upperBuyerSet_iff_buyerRole (v : Fin n)
    (b : s.ListedBuyer G) :
    b ∈ s.upperBuyerSet G v ↔ s.buyerRole G b = .upper v := by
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
    · have huv : u = v := by simpa [buyerRole] using hrole
      subst u
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    · simp [buyerRole] at hrole

/-- The named upper anchors form exactly one buyer-role fiber. -/
theorem mem_upperAnchorSet_iff_buyerRole (v : Fin n)
    (b : s.ListedBuyer G) :
    b ∈ s.upperAnchorSet G v ↔ s.buyerRole G b = .upperAnchor v := by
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
    · simp [buyerRole] at hrole
    · have huv : u = v := by simpa [buyerRole] using hrole
      subst u
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

/-- Only upper buyers and upper anchors value this vertex's upper-reference goods. -/
theorem upperReference_approver_only (v : Fin n)
    (b : s.ListedBuyer G) (g : s.MarketGood G)
    (hg : g ∈ s.upperReferenceGoodSet G v)
    (hu : s.marketUtility G b g ≠ 0) :
    b ∈ s.upperBuyerSet G v ∪ s.upperAnchorSet G v := by
  have hgood := (s.mem_upperReferenceGoodSet_iff_goodRole G v g).mp hg
  cases hrole : s.buyerRole G b with
  | lower u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | upper u =>
      have huv : u = v := by
        by_contra hne
        have hz : s.marketUtility G b g = 0 := by
          have hne' : v ≠ u := Ne.symm hne
          simp [marketUtility, hrole, hgood, hne, hne']
        exact hu hz
      exact Finset.mem_union.mpr
        (Or.inl ((s.mem_upperBuyerSet_iff_buyerRole G v b).mpr (huv ▸ hrole)))
  | floor u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | wire u w =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | floorAnchor u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | upperAnchor u =>
      have huv : u = v := by
        by_contra hne
        have hz : s.marketUtility G b g = 0 := by
          have hne' : v ≠ u := Ne.symm hne
          simp [marketUtility, hrole, hgood, hne, hne']
        exact hu hz
      exact Finset.mem_union.mpr
        (Or.inr ((s.mem_upperAnchorSet_iff_buyerRole G v b).mpr (huv ▸ hrole)))

/-- The upper-reference price cap with its approver condition proved from
actual buyer and good roles. -/
theorem upperReferencePrice_nominalUpper_of_uniform
    (hG : G.IsAdmissible) (v : Fin n)
    (ε r : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = r) :
    r ≤ (((s.upperEndpoint : ℚ) : ℝ) +
      ((s.referenceTolerance : ℚ) : ℝ)) / 2 * (1 + ε) := by
  classical
  apply s.upperReferencePrice_nominalUpper_of_approver G hG v ε r hε x p hHZ hprice
  intro i hi g hg
  have hg' := (s.mem_goodSetFin_iff G hG
    (s.upperReferenceGoodSet G v) g).mp hg
  have hi' : (s.buyerEquivFin G).symm i ∉
      s.upperBuyerSet G v ∪ s.upperAnchorSet G v := by
    intro hmem
    exact hi ((s.mem_buyerSetFin_iff G
      (s.upperBuyerSet G v ∪ s.upperAnchorSet G v) i).mpr hmem)
  have hz : s.marketUtility G ((s.buyerEquivFin G).symm i)
      ((s.goodEquivFin G hG).symm g) = 0 := by
    by_contra hnonzero
    exact hi' (s.upperReference_approver_only G v _ _ hg' hnonzero)
  change ((s.marketUtility G ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 0
  exact_mod_cast hz

end ThresholdMarketScale
end FairDivision.FE.Hardness
