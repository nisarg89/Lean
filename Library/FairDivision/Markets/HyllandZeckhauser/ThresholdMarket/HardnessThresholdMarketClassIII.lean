import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassBounds
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassTransport
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNamedUtility

/-!
# Upper and wire class-(iii) buyers in the threshold source market

At each vertex the high-good group has supply 32, while upper and wire
populations have at least 64 buyers. Their utility rows are identical within
each population and value all other goods at most one half.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Cast the two class-(iii) utility bounds before instantiating a market
row. Keeping this scalar step separate avoids unfolding the dependent
buyer/good encodings while normalizing the rational half. -/
private theorem rat_le_namedHigh_cast {P : Prop} [Decidable P] {z : ℚ}
    (h : z ≤ if P then (1 : ℚ) else 1 / 2) :
    (z : ℝ) ≤ if P then (1 : ℝ) else 1 / 2 := by
  have hcast : (z : ℝ) ≤ ((if P then 1 else 1 / 2 : ℚ) : ℝ) :=
    (Rat.cast_le (K := ℝ)).mpr h
  simpa only [apply_ite, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using hcast

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Every upper buyer meets the FE class-(iii) source promise. -/
theorem upperBuyer_sourceClassIII (hG : G.IsAdmissible)
    (v : Fin n) (a : Fin (s.upperBuyers (G.outNeighbors v).card)) :
    SourceClassIII (s.marketValueFin G hG)
      ((s.buyerEquivFin G)
        (⟨v, .inr (.inl a)⟩ : s.ListedBuyer G)) := by
  classical
  apply s.sourceClassIII_of_typed G hG
    (s.upperBuyerSet G v) (s.highGoodSet G v)
    ⟨v, .inr (.inl a)⟩
  · unfold upperBuyerSet
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · intro r hr g
    obtain ⟨b, _, hbr⟩ := Finset.mem_image.mp hr
    subst r
    exact s.upperUtility_eq G v b a g
  · intro r hr g
    obtain ⟨b, _, hbr⟩ := Finset.mem_image.mp hr
    subst r
    have hu := s.upperUtility_le_namedHigh G v b g
    exact rat_le_namedHigh_cast hu
  · have hn := s.two_highGoods_le_upperBuyers
      (G.outNeighbors v).card (hG.2.2 v).1
    rw [s.highGoodSet_card G v, s.upperBuyerSet_card G v]
    have hn' : (2 : ℝ) * (s.highGoods : ℝ) ≤
        (s.upperBuyers (G.outNeighbors v).card : ℝ) := by
      exact_mod_cast hn
    linarith

/-- Every buyer on a directed wire meets class (iii), with high goods
at the wire's head. -/
theorem wireBuyer_sourceClassIII (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity) :
    SourceClassIII (s.marketValueFin G hG)
      ((s.buyerEquivFin G)
        (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) := by
  classical
  apply s.sourceClassIII_of_typed G hG
    (s.wireBuyerSet G u v) (s.highGoodSet G v.1)
    ⟨u, .inr (.inr (.inr (.inl (a, v))))⟩
  · unfold wireBuyerSet
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · intro r hr g
    obtain ⟨b, _, hbr⟩ := Finset.mem_image.mp hr
    subst r
    exact s.wireUtility_eq G u v b a g
  · intro r hr g
    obtain ⟨b, _, hbr⟩ := Finset.mem_image.mp hr
    subst r
    have hu := s.wireUtility_le_namedHigh G u v b g
    exact rat_le_namedHigh_cast hu
  · have hn := s.two_highGoods_le_wireMultiplicity
    rw [s.highGoodSet_card G v.1, s.wireBuyerSet_card G u v]
    have hn' : (2 : ℝ) * (s.highGoods : ℝ) ≤
        (s.wireMultiplicity : ℝ) := by
      exact_mod_cast hn
    linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
