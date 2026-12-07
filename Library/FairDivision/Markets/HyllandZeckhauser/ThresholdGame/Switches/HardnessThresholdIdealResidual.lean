import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdWirePaymentIdentity

/-!
# Finite incident-wire cancellation for the threshold target account

This is the finite algebra of manuscript Lemma 4.11, including both
contributions of a self-loop.  The per-wire payment expansion is the input;
the target-revenue and population-count identities are named separately so
the concrete market can discharge them from its supply definitions.

The finite identity is audited separately from its concrete market inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Summing the source and destination payments over incident wires leaves
one outgoing leading term, the incoming encoded sum, and signed error. -/
theorem idealIncidentWireRevenue_eq
    {α : Type*} [Fintype α] [DecidableEq α]
    (incoming outgoing : Finset α)
    (K ξRoot : ℝ) (ξ incomingPayment outgoingPayment incomingError outgoingError : α → ℝ)
    (hin : ∀ u ∈ incoming,
      incomingPayment u = 3 - 2 * ξ u + incomingError u)
    (hout : ∀ t ∈ outgoing,
      outgoingPayment t = 3 - 2 * ξRoot + outgoingError t) :
    outgoing.sum (fun t => K - outgoingPayment t) +
      incoming.sum incomingPayment =
      (outgoing.card : ℝ) * (K - 3 + 2 * ξRoot) +
        3 * (incoming.card : ℝ) -
        2 * incoming.sum ξ +
        (incoming.sum incomingError -
          outgoing.sum outgoingError) := by
  classical
  have houtSum :
      outgoing.sum (fun t => K - outgoingPayment t) =
        outgoing.sum (fun t => K - (3 - 2 * ξRoot + outgoingError t)) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [hout t ht]
  have hinSum :
      incoming.sum incomingPayment =
        incoming.sum (fun u => 3 - 2 * ξ u + incomingError u) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [hin u hu]
  rw [houtSum, hinSum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring_nf

/-- Lemma 4.11's exact residual after the explicit target-revenue slope
and the population-count cancellation have been supplied.  The latter is
`4k·outdegree − b_v − c_v − 3·indegree = −1` for this market. -/
theorem idealTargetResidual_eq_signedIncoming
    {α : Type*} [Fintype α] [DecidableEq α]
    (incoming outgoing : Finset α)
    (k K ξRoot R b c : ℝ)
    (ξ incomingPayment outgoingPayment incomingError outgoingError : α → ℝ)
    (hin : ∀ u ∈ incoming,
      incomingPayment u = 3 - 2 * ξ u + incomingError u)
    (hout : ∀ t ∈ outgoing,
      outgoingPayment t = 3 - 2 * ξRoot + outgoingError t)
    (hRevenue : R = (outgoing.card : ℝ) *
      (4 * k + (K - 3 + 2 * ξRoot)))
    (hCounts : (outgoing.card : ℝ) * (4 * k) - b - c -
      3 * (incoming.card : ℝ) = -1) :
    R - b - c -
      (outgoing.sum (fun t => K - outgoingPayment t) +
        incoming.sum incomingPayment) =
      2 * incoming.sum ξ - 1 -
        (incoming.sum incomingError -
          outgoing.sum outgoingError) := by
  have hWire := idealIncidentWireRevenue_eq incoming outgoing K ξRoot ξ
    incomingPayment outgoingPayment incomingError outgoingError hin hout
  rw [hWire, hRevenue]
  linarith

end FairDivision.FE.Hardness
