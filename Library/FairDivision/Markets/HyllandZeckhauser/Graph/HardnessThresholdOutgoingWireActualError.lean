import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowMiddleTargetRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWireLowFiberError
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireActualError

/-!
# Claim 3 outgoing-wire low-payment error

Distinct outgoing edges have disjoint numbered buyer fibers.  Summing
their low-payment errors produces the outgoing half of the signed
incident-wire accounting estimate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Different successors of `v` have disjoint numbered outgoing buyers. -/
theorem outgoingWireBuyerFin_pairwiseDisjoint (v : Fin n) :
    Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (G.outNeighbors v)))
      (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)) := by
  classical
  intro w _ z _ hne
  apply Finset.disjoint_left.mpr
  intro i hiW hiZ
  have hiW' := (s.mem_buyerSetFin_iff G (s.wireBuyerSet G v w) i).mp hiW
  have hiZ' := (s.mem_buyerSetFin_iff G (s.wireBuyerSet G v z) i).mp hiZ
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hiW'
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hiZ'
  have hroleW : s.buyerRole G ((s.buyerEquivFin G).symm i) =
      .wire v w.1 := by rw [← ha]; rfl
  have hroleZ : s.buyerRole G ((s.buyerEquivFin G).symm i) =
      .wire v z.1 := by rw [← hb]; rfl
  have htarget : w.1 = z.1 := by
    have h : BuyerRole.wire v w.1 = BuyerRole.wire v z.1 :=
      hroleW.symm.trans hroleZ
    exact (BuyerRole.wire.inj h).2
  exact hne (Subtype.ext htarget)

/-- The outgoing role-filtered payers in the target account are exactly
this disjoint union of actual numbered edge fibers. -/
theorem outgoingRolePayersFin_eq_fiberUnion (v : Fin n) :
    s.targetRolePayersFin G
      (fun r => ∃ w : Fin n, r = .wire v w) =
      (Finset.univ : Finset (G.outNeighbors v)).biUnion
        (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)) := by
  classical
  ext i
  have hleft : i ∈ s.targetRolePayersFin G
      (fun r => ∃ w : Fin n, r = .wire v w) ↔
      ∃ w : Fin n,
        s.buyerRole G ((s.buyerEquivFin G).symm i) = .wire v w := by
    simp [targetRolePayersFin]
  have hright : i ∈
      (Finset.univ : Finset (G.outNeighbors v)).biUnion
        (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)) ↔
      ∃ w : G.outNeighbors v,
        (s.buyerEquivFin G).symm i ∈ s.wireBuyerSet G v w := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hi⟩
      exact ⟨w, (s.mem_buyerSetFin_iff G _ i).mp hi⟩
    · rintro ⟨w, hi⟩
      exact ⟨w, (s.mem_buyerSetFin_iff G _ i).mpr hi⟩
  rw [hleft, hright]
  let b := (s.buyerEquivFin G).symm i
  change (∃ w : Fin n, s.buyerRole G b = .wire v w) ↔
    (∃ w : G.outNeighbors v, b ∈ s.wireBuyerSet G v w)
  constructor
  · rintro ⟨w, hrole⟩
    rcases b with ⟨source, t⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with a | t
    · simp [buyerRole] at hrole
    rcases t with pair | t
    · rcases pair with ⟨a, edge⟩
      have hsource : source = v := by
        have hh : BuyerRole.wire source edge.1 = BuyerRole.wire v w := by
          simpa [buyerRole] using hrole
        exact (BuyerRole.wire.inj hh).1
      subst source
      refine ⟨edge, ?_⟩
      unfold wireBuyerSet
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    rcases t with a | t
    · simp [buyerRole] at hrole
    · simp [buyerRole] at hrole
  · rintro ⟨w, hw⟩
    unfold wireBuyerSet at hw
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hw
    refine ⟨w.1, ?_⟩
    rw [← ha]
    rfl

/-- The actual low payment over all outgoing numbered fibers differs
from the ideal outgoing incident-wire sum by the sum of the edge errors. -/
theorem outgoingWireFin_actualIdealLowPaymentError
    (hG : G.IsAdmissible) (v : Fin n)
    (ε q pSource E : ℝ) (P : Fin n → ℝ)
    (hε : 0 ≤ ε) (hE : 0 ≤ E)
    (hq0 : 0 ≤ q) (hqhi : q ≤ 11 / 10) (hq1 : q < 1)
    (hpSource0 : 0 ≤ pSource / 4)
    (hpSourceHi : pSource / 4 ≤ 11 / 10)
    (hqDiff : |q - pSource / 4| ≤ E)
    (hPlo : ∀ w ∈ G.outNeighbors v, 7 / 2 ≤ P w)
    (hPhi : ∀ w ∈ G.outNeighbors v, P w ≤ 5)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (gL : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (gH : (w : G.outNeighbors v) → Fin (s.marketSize G))
    (hgH : ∀ w : G.outNeighbors v,
      gH w ∈ s.goodSetFin G hG (s.highGoodSet G w.1))
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceH : ∀ w : G.outNeighbors v,
      ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G w.1), p g = P w.1) :
    |(∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
          (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) -
      ∑ w : G.outNeighbors v,
        ((s.wireMultiplicity : ℝ) -
          ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
            pSource (P w.1))| ≤
      ((G.outNeighbors v).card : ℝ) *
        ((s.wireMultiplicity : ℝ) * (35 * ε + 4 * E)) := by
  classical
  let F : G.outNeighbors v → Finset (Fin (s.marketSize G)) :=
    fun w => s.buyerSetFin G (s.wireBuyerSet G v w)
  let pay : Fin (s.marketSize G) → ℝ := fun i =>
    ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g
  let ideal : G.outNeighbors v → ℝ := fun w =>
    (s.wireMultiplicity : ℝ) -
      ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ) pSource (P w.1)
  have hpair : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (G.outNeighbors v))) F :=
    s.outgoingWireBuyerFin_pairwiseDisjoint G v
  have hrow (w : G.outNeighbors v) :
      |(∑ i ∈ F w, pay i) - ideal w| ≤
        (s.wireMultiplicity : ℝ) * (35 * ε + 4 * E) :=
    s.wireBuyerSetFin_lowActualIdealPaymentError G hG v w
      ε (P w.1) q pSource E hε
      (hPlo w.1 w.2) (hPhi w.1 w.2)
      hq0 hqhi hq1 hpSource0 hpSourceHi hE hqDiff
      x p hHZ gL (gH w) hgL (hgH w) hpriceL (hpriceH w)
  change |(∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion F,
      pay i) - ∑ w : G.outNeighbors v, ideal w| ≤ _
  rw [Finset.sum_biUnion hpair, ← Finset.sum_sub_distrib]
  calc
    |∑ w : G.outNeighbors v, ((∑ i ∈ F w, pay i) - ideal w)| ≤
        ∑ w : G.outNeighbors v,
          |(∑ i ∈ F w, pay i) - ideal w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) * (35 * ε + 4 * E)) := by
      apply Finset.sum_le_sum
      intro w _
      exact hrow w
    _ = ((G.outNeighbors v).card : ℝ) *
          ((s.wireMultiplicity : ℝ) * (35 * ε + 4 * E)) := by simp

end ThresholdMarketScale
end FairDivision.FE.Hardness
