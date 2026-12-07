import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdConcreteTargetAccount
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdIncomingWireActualError
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdOutgoingWireActualError

/-!
# Exact actual incident-wire account at a target vertex

The target account's low-wire role filter is the disjoint union of its
outgoing edge fibers.  Its high-wire role filter is the incoming union.
This file rewrites the actual target-wire term into those two sums and
combines their separate errors against the manuscript's ideal incident
wire expression.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual target-wire payment is exactly outgoing low plus incoming
high payment, with self-loops contributing to both distinct good groups. -/
theorem targetWirePaymentFin_eq_actualIncident
    (hG : G.IsAdmissible) (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) :
    s.targetWirePaymentFin G hG v x p =
      (∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
          (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) := by
  rw [targetWirePaymentFin, targetPaymentFin,
    s.outgoingRolePayersFin_eq_fiberUnion G v,
    s.highTargetIncomingPayersFin_eq_incomingWireBuyerSetFin G v]
  rfl

/-- Quantitative actual-to-ideal incident error, from the already
separate incoming-high and outgoing-low estimates. -/
theorem targetWirePaymentFin_actualIdealError
    (hG : G.IsAdmissible) (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (pSource : Fin n → ℝ) (pTarget : Fin n → ℝ)
    (outError inError : ℝ)
    (hout :
      |(∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
            (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
          ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) -
        ∑ w : G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) -
            idealWireHighPayment (s.wireMultiplicity : ℝ)
              (pSource v) (pTarget w.1))| ≤ outError)
    (hin :
      |(∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) -
        ∑ u : G.inNeighbors v,
          idealWireHighPayment (s.wireMultiplicity : ℝ)
            (pSource u.1) (pTarget v)| ≤ inError) :
    |s.targetWirePaymentFin G hG v x p -
      ((∑ w : G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) -
            idealWireHighPayment (s.wireMultiplicity : ℝ)
              (pSource v) (pTarget w.1))) +
        (∑ u : G.inNeighbors v,
          idealWireHighPayment (s.wireMultiplicity : ℝ)
            (pSource u.1) (pTarget v)))| ≤ outError + inError := by
  rw [s.targetWirePaymentFin_eq_actualIncident G hG v x p]
  calc
    |((∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
            (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
          ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) +
        (∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g)) -
        ((∑ w : G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) -
            idealWireHighPayment (s.wireMultiplicity : ℝ)
              (pSource v) (pTarget w.1))) +
        (∑ u : G.inNeighbors v,
          idealWireHighPayment (s.wireMultiplicity : ℝ)
            (pSource u.1) (pTarget v)))| =
        |((∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
            (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
          ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) -
          ∑ w : G.outNeighbors v,
            ((s.wireMultiplicity : ℝ) -
              idealWireHighPayment (s.wireMultiplicity : ℝ)
                (pSource v) (pTarget w.1))) +
         ((∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) -
          ∑ u : G.inNeighbors v,
            idealWireHighPayment (s.wireMultiplicity : ℝ)
              (pSource u.1) (pTarget v))| := by
            congr 1
            ring
    _ ≤ outError + inError := by
      calc
        _ ≤ |(∑ i ∈ (Finset.univ : Finset (G.outNeighbors v)).biUnion
              (fun w => s.buyerSetFin G (s.wireBuyerSet G v w)),
            ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g * x i g) -
            ∑ w : G.outNeighbors v,
              ((s.wireMultiplicity : ℝ) -
                idealWireHighPayment (s.wireMultiplicity : ℝ)
                  (pSource v) (pTarget w.1))| +
          |(∑ i ∈ s.buyerSetFin G (s.incomingWireBuyerSet G v),
            ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) -
            ∑ u : G.inNeighbors v,
              idealWireHighPayment (s.wireMultiplicity : ℝ)
                (pSource u.1) (pTarget v)| := abs_add_le _ _
        _ ≤ outError + inError := add_le_add hout hin

end ThresholdMarketScale
end FairDivision.FE.Hardness
