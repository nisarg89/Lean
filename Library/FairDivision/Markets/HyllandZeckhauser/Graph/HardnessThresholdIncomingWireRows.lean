import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleMembership
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSetTransport
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleUtility

/-!
# Actual incoming-wire populations and utility rows

The incoming wires at a threshold vertex are the union of the named wire
buyer fibers over its graph in-neighbors. This makes the `2K` population
bound apply to the actual buyers. Their square-market utility row has value
one on the head's high goods, one half on the source's low goods, and zero
elsewhere.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Turn a graph in-neighbor into the corresponding outgoing edge. -/
def incomingAsOutgoing (v : Fin n) (u : G.inNeighbors v) :
    G.outNeighbors u.1 :=
  ⟨v, by simpa [ThresholdGraph.inNeighbors, ThresholdGraph.outNeighbors] using u.2⟩

/-- The actual buyer population on all wires entering `v`. -/
noncomputable def incomingWireBuyerSet (v : Fin n) :
    Finset (s.ListedBuyer G) := by
  classical
  exact (Finset.univ : Finset (G.inNeighbors v)).biUnion
    (fun u => s.wireBuyerSet G u.1 (incomingAsOutgoing G v u))

/-- Every incoming-wire buyer belongs to a named actual edge fiber. -/
theorem mem_incomingWireBuyerSet_iff (v : Fin n)
    (b : s.ListedBuyer G) :
    b ∈ s.incomingWireBuyerSet G v ↔
      ∃ u : G.inNeighbors v,
        b ∈ s.wireBuyerSet G u.1 (incomingAsOutgoing G v u) := by
  classical
  simp [incomingWireBuyerSet]

/-- The exact graph indegree promise bounds the total incoming wire
population by `2K`, without assuming the edge fibers are disjoint. -/
theorem incomingWireBuyerSet_card_le (hG : G.IsAdmissible)
    (v : Fin n) :
    (s.incomingWireBuyerSet G v).card ≤ 24 * s.k := by
  classical
  have hunion :
      (s.incomingWireBuyerSet G v).card ≤
        (G.inNeighbors v).card * s.wireMultiplicity := by
    unfold incomingWireBuyerSet
    have h :
        ((Finset.univ : Finset (G.inNeighbors v)).biUnion
          (fun u => s.wireBuyerSet G u.1 (incomingAsOutgoing G v u))).card ≤
          (Finset.univ : Finset (G.inNeighbors v)).card *
            s.wireMultiplicity := by
      apply Finset.card_biUnion_le_card_mul
      intro u _
      rw [s.wireBuyerSet_card G u.1 (incomingAsOutgoing G v u)]
    simpa only [Finset.card_univ, Fintype.card_coe] using h
  have hdegree := hG.2.1 v
  have hCount:=Nat.mul_le_mul_right s.wireMultiplicity hdegree
  unfold wireMultiplicity at hunion hCount
  nlinarith

/-- The square `Fin` encoding preserves the same incoming-wire count. -/
theorem incomingWireBuyerSetFin_card_le (hG : G.IsAdmissible)
    (v : Fin n) :
    (s.buyerSetFin G (s.incomingWireBuyerSet G v)).card ≤
      24 * s.k := by
  rw [s.buyerSetFin_card]
  exact s.incomingWireBuyerSet_card_le G hG v

/-- The exact square-market utility row of a buyer on an actual wire.
This specializes the market's typed three-valued table to named groups. -/
theorem wireBuyer_marketValueFin_eq (hG : G.IsAdmissible)
    (u : Fin n) (v : G.outNeighbors u) (a : Fin s.wireMultiplicity)
    (g : Fin (s.marketSize G)) :
    s.marketValueFin G hG
      ((s.buyerEquivFin G)
        (⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ : s.ListedBuyer G)) g =
      if g ∈ s.goodSetFin G hG (s.lowGoodSet G u) then 1 / 2
      else if g ∈ s.goodSetFin G hG (s.highGoodSet G v.1) then 1
      else 0 := by
  classical
  let typedGood := (s.goodEquivFin G hG).symm g
  have hlow :
      g ∈ s.goodSetFin G hG (s.lowGoodSet G u) ↔
        s.goodRole G typedGood = .low u :=
    (s.mem_goodSetFin_iff G hG (s.lowGoodSet G u) g).trans
      (s.mem_lowGoodSet_iff_goodRole G u typedGood)
  have hhigh :
      g ∈ s.goodSetFin G hG (s.highGoodSet G v.1) ↔
        s.goodRole G typedGood = .high v.1 :=
    (s.mem_goodSetFin_iff G hG (s.highGoodSet G v.1) g).trans
      (s.mem_highGoodSet_iff_goodRole G v.1 typedGood)
  simp only [marketValueFin, Equiv.symm_apply_apply]
  change ((if s.goodRole G typedGood = .low u then (1 / 2 : ℚ)
    else if s.goodRole G typedGood = .high v.1 then 1 else 0 : ℚ) : ℝ) = _
  by_cases hL : s.goodRole G typedGood = .low u
  · have hgL := hlow.mpr hL
    simp [hL, hgL]
  · have hgL : g ∉ s.goodSetFin G hG (s.lowGoodSet G u) :=
      fun hg => hL (hlow.mp hg)
    by_cases hH : s.goodRole G typedGood = .high v.1
    · have hgH := hhigh.mpr hH
      simp [hL, hgL, hH, hgH]
    · have hgH : g ∉ s.goodSetFin G hG (s.highGoodSet G v.1) :=
        fun hg => hH (hhigh.mp hg)
      simp [hL, hgL, hH, hgH]

end ThresholdMarketScale
end FairDivision.FE.Hardness
