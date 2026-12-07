import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetCountIdentity

/-!
# Exact ideal target account for the restricted-HZ threshold market

The named target supplies, lower-link and upper-buyer populations, and
`K=12k` wire multiplicity yield the manuscript's exact ideal residual.
The high-price window is used only to keep the ideal wire denominators
strictly positive. Actual HZ payments are not silently identified with
ideal payments; their error bridge is separate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The source scale turns the ideal payment into `3-2ξ` plus the signed
price-difference error, with the market's actual encoded coordinate. -/
theorem idealWireHighPayment_marketExpansion
    (pSource pTarget : ℝ)
    (hden : pTarget - pSource / 4 ≠ 0) :
    ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
      pSource pTarget =
      3 - 2 * ((pSource - (s.lowerEndpoint : ℝ)) /
        ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
      ThresholdMarketScale.idealWireHighError
        ((pSource - (s.lowerEndpoint : ℝ)) /
          ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
        pSource pTarget := by
  have hkNat : 0 < s.k := (by decide : 0 < 28032).trans_le s.k_lower
  have hgap :
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) =
        1 / (2 * (s.k : ℝ)) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using congrArg (fun a : ℚ => (a : ℝ)) s.endpointGap_eq
  have hL : (s.lowerEndpoint : ℝ) =
      4 - 3 / (4 * (s.k : ℝ)) := by
    norm_num [lowerEndpoint]
  have hscale :
      (s.wireMultiplicity : ℝ) * (1 - pSource / 4) =
        (3 / 4) *
          (3 - 2 * ((pSource - (s.lowerEndpoint : ℝ)) /
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))) := by
    rw [hgap, hL]
    simpa only [wireMultiplicity, Nat.cast_mul, Nat.cast_ofNat] using
      idealWire_scale_identity s.k hkNat pSource
  exact idealWireHighPayment_eq_encoded_add_error
    (s.wireMultiplicity : ℝ) pSource pTarget
    ((pSource - (s.lowerEndpoint : ℝ)) /
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
    hscale hden

/-- The ideal target revenue slope is exactly the revenue form required
by the finite incident-wire cancellation. -/
theorem idealTargetRevenue_incidentSlope
    (o : ℕ) (pRoot : ℝ) :
    (4 * (s.k : ℝ) * (o : ℝ)) * pRoot =
      (o : ℝ) *
        (4 * (s.k : ℝ) +
          ((s.wireMultiplicity : ℝ) - 3 +
            2 * ((pRoot - (s.lowerEndpoint : ℝ)) /
              ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))))) := by
  have hkNat : 0 < s.k := (by decide : 0 < 28032).trans_le s.k_lower
  have hk : (s.k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hkNat)
  have hgap :
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) =
        1 / (2 * (s.k : ℝ)) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using congrArg (fun a : ℚ => (a : ℝ)) s.endpointGap_eq
  have hL : (s.lowerEndpoint : ℝ) =
      4 - 3 / (4 * (s.k : ℝ)) := by
    norm_num [lowerEndpoint]
  rw [hgap, hL]
  simp only [wireMultiplicity, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hk]
  ring

/-- The literal ideal target revenue minus ideal incoming and outgoing
wire expenditure has exactly the encoded incoming-neighbor residual.
Self-loops occur on both sides of the incident-wire account. -/
theorem idealTargetAccount_marketIdentity
    (hG : G.IsAdmissible) (v : Fin n)
    (highPrice : Fin n → ℝ)
    (hprice : ∀ u : Fin n, 7 / 2 ≤ highPrice u ∧
      highPrice u ≤ 22 / 5) :
    (4 * (s.k : ℝ) * ((G.outNeighbors v).card : ℝ)) *
        highPrice v -
      (s.lowerLinks (G.inNeighbors v).card : ℝ) -
      (s.upperBuyers (G.outNeighbors v).card : ℝ) -
      ((∑ w ∈ G.outNeighbors v,
          ((s.wireMultiplicity : ℝ) -
            ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
              (highPrice v) (highPrice w))) +
        (∑ u ∈ G.inNeighbors v,
          ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
            (highPrice u) (highPrice v))) =
      2 * (∑ u ∈ G.inNeighbors v,
        (highPrice u - (s.lowerEndpoint : ℝ)) /
          ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) - 1 -
      ((∑ u ∈ G.inNeighbors v,
          ThresholdMarketScale.idealWireHighError
            ((highPrice u - (s.lowerEndpoint : ℝ)) /
              ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
            (highPrice u) (highPrice v)) -
        (∑ w ∈ G.outNeighbors v,
          ThresholdMarketScale.idealWireHighError
            ((highPrice v - (s.lowerEndpoint : ℝ)) /
              ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
            (highPrice v) (highPrice w))) := by
  classical
  have hden (u w : Fin n) :
      highPrice w - highPrice u / 4 ≠ 0 := by
    have hu := hprice u
    have hw := hprice w
    have hpos : 0 < highPrice w - highPrice u / 4 := by
      linarith
    exact ne_of_gt hpos
  let ξ : Fin n → ℝ := fun u =>
    (highPrice u - (s.lowerEndpoint : ℝ)) /
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))
  let inPay : Fin n → ℝ := fun u =>
    ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
      (highPrice u) (highPrice v)
  let outPay : Fin n → ℝ := fun w =>
    ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
      (highPrice v) (highPrice w)
  let inError : Fin n → ℝ := fun u =>
    ThresholdMarketScale.idealWireHighError (ξ u) (highPrice u) (highPrice v)
  let outError : Fin n → ℝ := fun w =>
    ThresholdMarketScale.idealWireHighError (ξ v) (highPrice v) (highPrice w)
  have hin : ∀ u ∈ G.inNeighbors v,
      inPay u = 3 - 2 * ξ u + inError u := by
    intro u _
    exact s.idealWireHighPayment_marketExpansion
      (highPrice u) (highPrice v) (hden u v)
  have hout : ∀ w ∈ G.outNeighbors v,
      outPay w = 3 - 2 * ξ v + outError w := by
    intro w _
    exact s.idealWireHighPayment_marketExpansion
      (highPrice v) (highPrice w) (hden v w)
  have hR :
      (4 * (s.k : ℝ) * ((G.outNeighbors v).card : ℝ)) *
          highPrice v =
        ((G.outNeighbors v).card : ℝ) *
          (4 * (s.k : ℝ) +
            ((s.wireMultiplicity : ℝ) - 3 + 2 * ξ v)) := by
    exact s.idealTargetRevenue_incidentSlope
      (G.outNeighbors v).card (highPrice v)
  have hCounts :
      ((G.outNeighbors v).card : ℝ) * (4 * (s.k : ℝ)) -
        (s.lowerLinks (G.inNeighbors v).card : ℝ) -
        (s.upperBuyers (G.outNeighbors v).card : ℝ) -
        3 * ((G.inNeighbors v).card : ℝ) = -1 :=
    s.targetPopulation_cancellation_real
      (G.inNeighbors v).card (G.outNeighbors v).card
      (hG.2.1 v) (hG.2.2 v).1
  have hmain := idealTargetResidual_eq_signedIncoming
    (G.inNeighbors v) (G.outNeighbors v)
    (s.k : ℝ) (s.wireMultiplicity : ℝ) (ξ v)
    ((4 * (s.k : ℝ) * ((G.outNeighbors v).card : ℝ)) * highPrice v)
    (s.lowerLinks (G.inNeighbors v).card : ℝ)
    (s.upperBuyers (G.outNeighbors v).card : ℝ)
    ξ inPay outPay inError outError hin hout hR hCounts
  exact hmain

end ThresholdMarketScale
end FairDivision.FE.Hardness
