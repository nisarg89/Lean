import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorReferenceRevenue
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZThreePopulationRevenue

/-!
# Low-good approvers in the explicit threshold market

A low good at vertex `v` is valued only by its floor buyers, lower-link
buyers, and wires outgoing from `v`. The finite role classification below
feeds Claim 1's low-revenue decomposition.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Exactly the buyers on wires originating at `v`, characterized by
the source component of their recorded role. -/
noncomputable def sourceWireBuyerSet (v : Fin n) :
    Finset (s.ListedBuyer G) := by
  classical
  exact Finset.univ.filter
    (fun b => ∃ w : Fin n, s.buyerRole G b = .wire v w)

/-- The named lower-link buyers form exactly one buyer-role fiber. -/
theorem mem_lowerBuyerSet_iff_buyerRole (v : Fin n)
    (b : s.ListedBuyer G) :
    b ∈ s.lowerBuyerSet G v ↔ s.buyerRole G b = .lower v := by
  classical
  constructor
  · intro hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    rfl
  · intro hrole
    rcases b with ⟨u, t⟩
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
    rcases t with a | t
    · simp [buyerRole] at hrole
    · simp [buyerRole] at hrole

/-- Only the three Claim 1 populations can value a low good at `v`. -/
theorem lowGood_approver_only (v : Fin n)
    (b : s.ListedBuyer G) (g : s.MarketGood G)
    (hg : g ∈ s.lowGoodSet G v)
    (hu : s.marketUtility G b g ≠ 0) :
    b ∈ s.floorBuyerSet G v ∪ s.sourceWireBuyerSet G v ∪
      s.lowerBuyerSet G v := by
  classical
  have hgood := (s.mem_lowGoodSet_iff_goodRole G v g).mp hg
  cases hrole : s.buyerRole G b with
  | lower u =>
      have huv : u = v := by
        by_contra hne
        have hz : s.marketUtility G b g = 0 := by
          have hne' : v ≠ u := Ne.symm hne
          simp [marketUtility, hrole, hgood, hne, hne']
        exact hu hz
      exact Finset.mem_union.mpr (Or.inr
        ((s.mem_lowerBuyerSet_iff_buyerRole G v b).mpr (huv ▸ hrole)))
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
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl ((s.mem_floorBuyerSet_iff_buyerRole G v b).mpr
          (huv ▸ hrole)))))
  | wire u w =>
      have huv : u = v := by
        by_contra hne
        have hz : s.marketUtility G b g = 0 := by
          have hne' : v ≠ u := Ne.symm hne
          simp [marketUtility, hrole, hgood, hne, hne']
        exact hu hz
      subst u
      have hwire : b ∈ s.sourceWireBuyerSet G v := by
        simp only [sourceWireBuyerSet, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨w, hrole⟩
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inr hwire)))
  | floorAnchor u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim
  | upperAnchor u =>
      have hz : s.marketUtility G b g = 0 := by
        simp [marketUtility, hrole, hgood]
      exact (hu hz).elim

/-- Claim 1 low-group revenue with actual role coverage. The floor-buyer
term remains its true expenditure, needed above the floor switch. -/
theorem lowGood_revenue_le_floorExpenditurePlusBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hprice : ∀ g ∈ s.goodSetFin G hG
      (s.lowGoodSet G v), p g = q) :
    (s.lowGoods (G.outNeighbors v).card : ℝ) * q ≤
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) +
      (((s.sourceWireBuyerSet G v).card : ℝ) +
        (s.lowerLinks (G.inNeighbors v).card : ℝ)) * (1 + ε) := by
  classical
  let H := s.goodSetFin G hG (s.lowGoodSet G v)
  let I₀ := s.buyerSetFin G (s.floorBuyerSet G v)
  let I₁ := s.buyerSetFin G (s.sourceWireBuyerSet G v)
  let I₂ := s.buyerSetFin G (s.lowerBuyerSet G v)
  have hzero : ∀ i, i ∉ I₀ → i ∉ I₁ → i ∉ I₂ →
      ∀ g ∈ H, s.marketValueFin G hG i g = 0 := by
    intro i hi₀ hi₁ hi₂ g hg
    let b := (s.buyerEquivFin G).symm i
    have hnot₀ : b ∉ s.floorBuyerSet G v := by
      intro hb
      exact hi₀ ((s.mem_buyerSetFin_iff G
        (s.floorBuyerSet G v) i).mpr hb)
    have hnot₁ : b ∉ s.sourceWireBuyerSet G v := by
      intro hb
      exact hi₁ ((s.mem_buyerSetFin_iff G
        (s.sourceWireBuyerSet G v) i).mpr hb)
    have hnot₂ : b ∉ s.lowerBuyerSet G v := by
      intro hb
      exact hi₂ ((s.mem_buyerSetFin_iff G
        (s.lowerBuyerSet G v) i).mpr hb)
    have hg' := (s.mem_goodSetFin_iff G hG
      (s.lowGoodSet G v) g).mp hg
    have hz : s.marketUtility G b
        ((s.goodEquivFin G hG).symm g) = 0 := by
      by_contra hnonzero
      have hmem := s.lowGood_approver_only G v b _ hg' hnonzero
      simp only [Finset.mem_union] at hmem
      rcases hmem with (h₀ | h₁) | h₂
      · exact hnot₀ h₀
      · exact hnot₁ h₁
      · exact hnot₂ h₂
    change ((s.marketUtility G b
      ((s.goodEquivFin G hG).symm g) : ℚ) : ℝ) = 0
    exact_mod_cast hz
  have hraw := hzUniformGroup_revenue_le_selectedPlusTwoBudgets
    ε q (s.marketValueFin G hG) x p hHZ H I₀ I₁ I₂ hprice hzero
  have hcount : H.card = s.lowGoods (G.outNeighbors v).card := by
    simpa [H] using (s.goodSetFin_card G hG
      (s.lowGoodSet G v)).trans (s.lowGoodSet_card G v)
  have hwire : I₁.card = (s.sourceWireBuyerSet G v).card := by
    exact s.buyerSetFin_card G _
  have hlower : I₂.card = s.lowerLinks (G.inNeighbors v).card := by
    exact (s.buyerSetFin_card G _).trans (s.lowerBuyerSet_card G v)
  rw [hcount, hwire, hlower] at hraw
  exact hraw

end ThresholdMarketScale
end FairDivision.FE.Hardness
