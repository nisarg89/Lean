import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWireActualError
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighBuyerPayment

/-!
# Claim 3 incoming-wire payment error in the actual market

Distinct incoming graph edges have disjoint numbered buyer fibers.  This
identity lets the `K`-copy error be summed over the actual in-neighbor set,
whose cardinality is at most two.  The source and high price comparisons
remain explicit Claim 1/2 inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Different graph predecessors of `v` have disjoint numbered wire-buyer
fibers after transport to the square `Fin` market. -/
theorem incomingWireBuyerFin_pairwiseDisjoint (v : Fin n) :
    Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (G.inNeighbors v)) : Set (G.inNeighbors v))
      (fun (u : G.inNeighbors v) => s.buyerSetFin G
        (s.wireBuyerSet G u.1 (incomingAsOutgoing G v u))) := by
  classical
  intro u _ w _ hne
  apply Finset.disjoint_left.mpr
  intro i hiU hiW
  have hiU' := (s.mem_buyerSetFin_iff G
    (s.wireBuyerSet G u.1 (incomingAsOutgoing G v u)) i).mp hiU
  have hiW' := (s.mem_buyerSetFin_iff G
    (s.wireBuyerSet G w.1 (incomingAsOutgoing G v w)) i).mp hiW
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hiU'
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hiW'
  have hroleU : s.buyerRole G ((s.buyerEquivFin G).symm i) =
      .wire u.1 v := by
    rw [← ha]
    rfl
  have hroleW : s.buyerRole G ((s.buyerEquivFin G).symm i) =
      .wire w.1 v := by
    rw [← hb]
    rfl
  have hsource : u.1 = w.1 := by
    have h : BuyerRole.wire u.1 v = BuyerRole.wire w.1 v :=
      hroleU.symm.trans hroleW
    exact (BuyerRole.wire.inj h).1
  exact hne (Subtype.ext hsource)

/-- The square-market incoming buyer set is the disjoint union of its
actual edge fibers, including the self-loop fiber when present. -/
theorem incomingWireBuyerSetFin_eq_fiberUnion (v : Fin n) :
    s.buyerSetFin G (s.incomingWireBuyerSet G v) =
      (Finset.univ : Finset (G.inNeighbors v)).biUnion
        (fun (u : G.inNeighbors v) => s.buyerSetFin G
          (s.wireBuyerSet G u.1 (incomingAsOutgoing G v u))) := by
  classical
  unfold buyerSetFin incomingWireBuyerSet
  rw [Finset.biUnion_image]

/-- The total actual high payment of all wires entering `v` differs
from the sum of their encoded ideal payments by at most one `K`-copy
error for each incoming edge. -/
theorem incomingWireFin_actualIdealPaymentError
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P E : ℝ) (q pSource : Fin n → ℝ)
    (hε : 0 ≤ ε) (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hE : 0 ≤ E)
    (hq0 : ∀ u ∈ G.inNeighbors v, 0 ≤ q u)
    (hqhi : ∀ u ∈ G.inNeighbors v, q u ≤ 11 / 10)
    (hq1 : ∀ u ∈ G.inNeighbors v, q u < 1)
    (hpSource0 : ∀ u ∈ G.inNeighbors v, 0 ≤ pSource u / 4)
    (hpSourceHi : ∀ u ∈ G.inNeighbors v, pSource u / 4 ≤ 11 / 10)
    (hqDiff : ∀ u ∈ G.inNeighbors v,
      |q u - pSource u / 4| ≤ E)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL : (u : G.inNeighbors v) → Fin (s.marketSize G))
    (hgL : ∀ u : G.inNeighbors v,
      gL u ∈ s.goodSetFin G hG (s.lowGoodSet G u.1))
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (hpriceL : ∀ u : G.inNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G u.1), p g = q u.1)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P) :
    |(∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) -
      ∑ u : G.inNeighbors v,
        ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
          (pSource u.1) P| ≤
      ((G.inNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) * (25 * ε + 4 * E)) := by
  classical
  let F : G.inNeighbors v → Finset (Fin (s.marketSize G)) :=
    fun u => s.buyerSetFin G
      (s.wireBuyerSet G u.1 (incomingAsOutgoing G v u))
  let pay : Fin (s.marketSize G) → ℝ := fun i =>
    ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g
  let ideal : G.inNeighbors v → ℝ := fun u =>
    ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ) (pSource u.1) P
  have hpair : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (G.inNeighbors v))) F :=
    s.incomingWireBuyerFin_pairwiseDisjoint G v
  have hrow (u : G.inNeighbors v) :
      |(∑ i ∈ F u, pay i) - ideal u| ≤
        (s.wireMultiplicity : ℝ) * (25 * ε + 4 * E) := by
    exact s.wireBuyerSetFin_actualIdealPaymentError G hG
      u.1 (incomingAsOutgoing G v u)
      ε P (q u.1) (pSource u.1) E hε hPlo hPhi
      (hq0 u.1 u.2) (hqhi u.1 u.2) (hq1 u.1 u.2)
      (hpSource0 u.1 u.2) (hpSourceHi u.1 u.2)
      hE (hqDiff u.1 u.2) x p hHZ
      (gL u) gH (hgL u) hgH (hpriceL u) hpriceH
  have hset := s.incomingWireBuyerSetFin_eq_fiberUnion G v
  change s.buyerSetFin G (s.incomingWireBuyerSet G v) =
    (Finset.univ : Finset (G.inNeighbors v)).biUnion F at hset
  change |(∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
      pay i) - ∑ u : G.inNeighbors v, ideal u| ≤ _
  rw [hset, Finset.sum_biUnion hpair,
    ← Finset.sum_sub_distrib]
  calc
    |∑ u : G.inNeighbors v, ((∑ i ∈ F u, pay i) - ideal u)| ≤
        ∑ u : G.inNeighbors v,
          |(∑ i ∈ F u, pay i) - ideal u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : G.inNeighbors v,
          ((s.wireMultiplicity : ℝ) * (25 * ε + 4 * E)) := by
      apply Finset.sum_le_sum
      intro u _
      exact hrow u
    _ = ((G.inNeighbors v).card : ℝ) *
          ((s.wireMultiplicity : ℝ) * (25 * ε + 4 * E)) := by simp

end ThresholdMarketScale
end FairDivision.FE.Hardness
