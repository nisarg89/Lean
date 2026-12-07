import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWireLowActualError

/-!
# Finite outgoing low-wire payment error

The paper's ideal outgoing low-wire contribution is `K` minus ideal high
payment.  This lemma sums the proved rowwise `35ε` low-payment error and
the quarter-price replacement error over any finite buyer fiber.  The
named market then has fiber size `K`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

theorem hzWireLowPopulation_actualIdealError
    {α : Type*} [DecidableEq α]
    (I : Finset α) (actualLow : α → ℝ)
    (ε P q q₀ E : ℝ)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 5)
    (hqlo : 0 ≤ q) (hqhi : q ≤ 11 / 10)
    (hq₀lo : 0 ≤ q₀) (hq₀hi : q₀ ≤ 11 / 10)
    (hE : 0 ≤ E) (hdiff : |q - q₀| ≤ E)
    (hrow : ∀ i ∈ I,
      |actualLow i - (1 - hzWireIdealPaymentPerBuyer P q)| ≤ 35 * ε) :
    |(∑ i ∈ I, actualLow i) -
      ((I.card : ℝ) -
        (I.card : ℝ) * hzWireIdealPaymentPerBuyer P q₀)| ≤
      (I.card : ℝ) * (35 * ε + 4 * E) := by
  classical
  have hprice :
      |hzWireIdealPaymentPerBuyer P q -
        hzWireIdealPaymentPerBuyer P q₀| ≤ 4 * E :=
    hzWireIdealHighPayment_priceError P q q₀ E
      hPlo hPhi hqlo hqhi hq₀lo hq₀hi hE hdiff
  have hpoint (i : α) (hi : i ∈ I) :
      |actualLow i - (1 - hzWireIdealPaymentPerBuyer P q₀)| ≤
        35 * ε + 4 * E := by
    calc
      |actualLow i - (1 - hzWireIdealPaymentPerBuyer P q₀)| =
          |(actualLow i - (1 - hzWireIdealPaymentPerBuyer P q)) +
            (hzWireIdealPaymentPerBuyer P q₀ -
              hzWireIdealPaymentPerBuyer P q)| := by
                congr 1
                ring
      _ ≤ |actualLow i - (1 - hzWireIdealPaymentPerBuyer P q)| +
          |hzWireIdealPaymentPerBuyer P q₀ -
            hzWireIdealPaymentPerBuyer P q| := abs_add_le _ _
      _ ≤ 35 * ε + 4 * E := by
        have hp : |hzWireIdealPaymentPerBuyer P q₀ -
            hzWireIdealPaymentPerBuyer P q| ≤ 4 * E := by
          simpa only [abs_sub_comm] using hprice
        exact add_le_add (hrow i hi) hp
  calc
    |(∑ i ∈ I, actualLow i) -
        ((I.card : ℝ) -
          (I.card : ℝ) * hzWireIdealPaymentPerBuyer P q₀)| =
        |∑ i ∈ I,
          (actualLow i - (1 - hzWireIdealPaymentPerBuyer P q₀))| := by
            congr 1
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
    _ ≤ ∑ i ∈ I,
          |actualLow i - (1 - hzWireIdealPaymentPerBuyer P q₀)| :=
      Finset.abs_sum_le_sum_abs
        (fun i => actualLow i - (1 - hzWireIdealPaymentPerBuyer P q₀)) I
    _ ≤ ∑ _i ∈ I, (35 * ε + 4 * E) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpoint i hi
    _ = (I.card : ℝ) * (35 * ε + 4 * E) := by
      rw [Finset.sum_const, nsmul_eq_mul]

end FairDivision.FE.Hardness
