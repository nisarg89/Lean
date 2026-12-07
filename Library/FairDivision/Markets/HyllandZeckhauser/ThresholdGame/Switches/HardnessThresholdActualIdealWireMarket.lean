import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdIncidentWireAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdIdealMarketAccount

/-!
# Actual versus ideal incident-wire payment in the named market

The incoming and outgoing estimates use subtype-indexed edge sums, whereas
the ideal target identity uses sums over the graph's neighbor sets. This
module proves their exact reindexing and composes the two already staged
actual-wire estimates. No equality of actual and ideal payments is assumed.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Reindex a finite sum over the subtype of members of a finite set. -/
theorem sum_neighborSubtype_eq_sum_finset
    {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ u : S, f u.1) = ∑ u ∈ S, f u := by
  classical
  simpa only [Finset.attach_eq_univ] using Finset.sum_attach S f

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Actual target-wire payment differs from its ideal incident-wire
account by at most the sum of the two directed edge-error budgets. -/
theorem targetWirePaymentFin_actualIdealMarketError
    (hG : G.IsAdmissible) (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (highPrice : Fin n → ℝ) (outError inError : ℝ)
    (hout :
      |(∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
            (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
          ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
            p g * x i g) -
        ∑ w : G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) -
            ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
              (highPrice v) (highPrice w.1))| ≤ outError)
    (hin :
      |(∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
            p g * x i g) -
        ∑ u : G.inNeighbors v,
          ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
            (highPrice u.1) (highPrice v)| ≤ inError) :
    |s.targetWirePaymentFin G hG v x p -
      ((∑ w ∈ G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) -
            ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
              (highPrice v) (highPrice w))) +
        (∑ u ∈ G.inNeighbors v,
          ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
            (highPrice u) (highPrice v)))| ≤
      outError + inError := by
  have hraw := s.targetWirePaymentFin_actualIdealError
    G hG v x p highPrice highPrice outError inError hout hin
  have hOutEq := sum_neighborSubtype_eq_sum_finset
    (G.outNeighbors v)
    (fun w => (s.wireMultiplicity : ℝ) -
      ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
        (highPrice v) (highPrice w))
  have hInEq := sum_neighborSubtype_eq_sum_finset
    (G.inNeighbors v)
    (fun u => ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
      (highPrice u) (highPrice v))
  rw [hOutEq, hInEq] at hraw
  exact hraw

end ThresholdMarketScale
end FairDivision.FE.Hardness
