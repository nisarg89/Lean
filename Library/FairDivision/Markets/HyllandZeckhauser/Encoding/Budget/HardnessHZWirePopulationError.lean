import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireActualIdealError
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWirePaymentIdentity

/-!
# Aggregating the actual-to-ideal wire payment error

This finite-sum bridge turns a per-buyer `25ε` demand error and a
quarter-price replacement error into the `K`-buyer error used by the target
account.  In the named threshold market, the population cardinality is
exactly `K`, while the price comparison supplies `E=O(Kε)`, yielding
`O(K²ε)` per wire.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Per-buyer ideal high payment at actual low and high prices. -/
noncomputable def hzWireIdealPaymentPerBuyer (P q : ℝ) : ℝ :=
  P * (1 - q) / (P - q)

/-- The mixed-benchmark equation identifies its high payment with
the rational ideal per-buyer formula. -/
theorem hzWireMixedPayment_eq_ideal (P q t : ℝ)
    (hD : P - q ≠ 0) (hmix : (P - q) * t = 1 - q) :
    P * t = hzWireIdealPaymentPerBuyer P q := by
  unfold hzWireIdealPaymentPerBuyer
  apply (eq_div_iff hD).2
  calc
    P * t * (P - q) = P * ((P - q) * t) := by ring
    _ = P * (1 - q) := by rw [hmix]

/-- Aggregate the two independent pointwise wire-payment errors. -/
theorem hzWirePopulation_actualIdealError
    {α : Type*} [DecidableEq α]
    (I : Finset α) (actual : α → ℝ)
    (ε P q q₀ E : ℝ)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hqlo : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hq₀lo : 0 ≤ q₀) (hq₀hi : q₀ ≤ 11 / 10)
    (hE : 0 ≤ E) (hdiff : |q - q₀| ≤ E)
    (hrow : ∀ i ∈ I,
      |actual i - hzWireIdealPaymentPerBuyer P q| ≤ 25 * ε) :
    |(∑ i ∈ I, actual i) -
      (I.card : ℝ) * hzWireIdealPaymentPerBuyer P q₀| ≤
      (I.card : ℝ) * (25 * ε + 4 * E) := by
  classical
  have hprice :
      |hzWireIdealPaymentPerBuyer P q -
        hzWireIdealPaymentPerBuyer P q₀| ≤ 4 * E := by
    exact hzWireIdealHighPayment_priceError P q q₀ E
      hPlo hPhi hqlo hqhi hq₀lo hq₀hi hE hdiff
  have hpoint (i : α) (hi : i ∈ I) :
      |actual i - hzWireIdealPaymentPerBuyer P q₀| ≤
        25 * ε + 4 * E := by
    calc
      |actual i - hzWireIdealPaymentPerBuyer P q₀| =
          |(actual i - hzWireIdealPaymentPerBuyer P q) +
            (hzWireIdealPaymentPerBuyer P q -
              hzWireIdealPaymentPerBuyer P q₀)| := by
              congr 1
              ring
      _ ≤ |actual i - hzWireIdealPaymentPerBuyer P q| +
          |hzWireIdealPaymentPerBuyer P q -
            hzWireIdealPaymentPerBuyer P q₀| := abs_add_le _ _
      _ ≤ 25 * ε + 4 * E := add_le_add (hrow i hi) hprice
  calc
    |(∑ i ∈ I, actual i) -
        (I.card : ℝ) * hzWireIdealPaymentPerBuyer P q₀| =
        |∑ i ∈ I, (actual i - hzWireIdealPaymentPerBuyer P q₀)| := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, |actual i - hzWireIdealPaymentPerBuyer P q₀| :=
      Finset.abs_sum_le_sum_abs
        (fun i => actual i - hzWireIdealPaymentPerBuyer P q₀) I
    _ ≤ ∑ _i ∈ I, (25 * ε + 4 * E) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpoint i hi
    _ = (I.card : ℝ) * (25 * ε + 4 * E) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- The same aggregate is the exact ideal-wire expression already used by
the finite incident-wire cancellation theorem. -/
theorem hzWireIdealPaymentPerBuyer_sum_eq_scale
    {α : Type*} [DecidableEq α]
    (I : Finset α) (P pSource : ℝ) :
    (I.card : ℝ) * hzWireIdealPaymentPerBuyer P (pSource / 4) =
      ThresholdMarketScale.idealWireHighPayment
        (I.card : ℝ) pSource P := by
  unfold hzWireIdealPaymentPerBuyer
    ThresholdMarketScale.idealWireHighPayment
  ring

end FairDivision.FE.Hardness
