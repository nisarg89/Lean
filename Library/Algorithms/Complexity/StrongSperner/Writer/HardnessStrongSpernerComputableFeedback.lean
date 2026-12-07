import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteGateReplacementComputable
import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackPreservation
import Mathlib.Tactic

/-!
# A finite-search implementation of the paper feedback circuit

The semantic feedback replacement is convenient for proofs, but its
choice of a matching address is classical. The source reduction needs
an executable gate lookup. Enumerating the `N*M` unary input addresses
and taking the first match gives the same finite gate array. This
module retains the extensional equality needed to transfer every
selection and producer theorem from the semantic form.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The feedback circuit with a computable finite gate selector. The
search scans precisely the original `N*M` unary input addresses. -/
def strongSpernerFeedbackCircuitFin
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1)) :
    PureCircuit
      (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5)
      (C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5) :=
  (freePurifyStrongSpernerSorterCircuit C hM q).replaceGatesFin
    (fun t : Fin (N * M) =>
      C.feedbackGateAddress (finProdFinEquiv.symm t))
    (fun t : Fin (N * M) =>
      C.feedbackReplacement hM rank (finProdFinEquiv.symm t))

/-- The finite selector and the semantic selector agree gate by gate. -/
theorem strongSpernerFeedbackCircuitFin_eq
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (rank : Fin N × Fin M → Fin (q + 1)) :
    strongSpernerFeedbackCircuitFin C hM rank =
      strongSpernerFeedbackCircuit C hM rank := by
  let base := freePurifyStrongSpernerSorterCircuit C hM q
  let address : Fin (N * M) →
      Fin (C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5) :=
    fun t => C.feedbackGateAddress (finProdFinEquiv.symm t)
  let replacement : Fin (N * M) →
      PureGate (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5) :=
    fun t => C.feedbackReplacement hM rank (finProdFinEquiv.symm t)
  have haddr : Function.Injective address := by
    intro x y hxy
    apply finProdFinEquiv.symm.injective
    exact C.feedbackGateAddress_injective hxy
  change base.replaceGatesFin address replacement =
    base.replaceGates C.feedbackGateAddress
      (C.feedbackReplacement hM rank)
  apply congrArg PureCircuit.mk
  funext g
  by_cases h : ∃ i : Fin N × Fin M,
      C.feedbackGateAddress i = g
  · obtain ⟨i, hi⟩ := h
    have ht : address (finProdFinEquiv i) = g := by
      simpa only [address,Equiv.symm_apply_apply] using hi
    calc
      (base.replaceGatesFin address replacement).gate g =
          replacement (finProdFinEquiv i) := by
        rw [← ht]
        exact base.replaceGatesFin_at address replacement
          haddr (finProdFinEquiv i)
      _ = C.feedbackReplacement hM rank i := by
        simp only [replacement,Equiv.symm_apply_apply]
      _ = (base.replaceGates C.feedbackGateAddress
          (C.feedbackReplacement hM rank)).gate g := by
        rw [← hi]
        exact (base.replaceGates_at C.feedbackGateAddress
          (C.feedbackReplacement hM rank)
          C.feedbackGateAddress_injective i).symm
  · have haway : ∀ t : Fin (N * M), address t ≠ g := by
      intro t ht
      exact h ⟨finProdFinEquiv.symm t, ht⟩
    have haway' : ∀ i : Fin N × Fin M,
        C.feedbackGateAddress i ≠ g := by
      intro i hi
      exact h ⟨i, hi⟩
    calc
      (base.replaceGatesFin address replacement).gate g =
          base.gate g :=
        base.replaceGatesFin_away address replacement g haway
      _ = (base.replaceGates C.feedbackGateAddress
          (C.feedbackReplacement hM rank)).gate g :=
        (base.replaceGates_away C.feedbackGateAddress
          (C.feedbackReplacement hM rank) g haway').symm

/-- The paper's exact copy count and selected rank, now with an
executable gate lookup. -/
def strongSpernerPaperCircuitFin
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :=
  strongSpernerFeedbackCircuitFin C hM
    (paperFeedbackRank N M hN hM)

/-- The executable source equals the paper circuit used in the
selection and solution proofs. -/
theorem strongSpernerPaperCircuitFin_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    strongSpernerPaperCircuitFin C hN hM =
      strongSpernerPaperCircuit C hN hM := by
  exact strongSpernerFeedbackCircuitFin_eq C hM
    (paperFeedbackRank N M hN hM)

/-- The concrete executable source has the same one-producer
property as the semantic paper source. -/
theorem strongSpernerPaperCircuitFin_producerWellFormed
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) :
    (strongSpernerPaperCircuitFin C hN hM).ProducerWellFormed := by
  rw [strongSpernerPaperCircuitFin_eq]
  exact strongSpernerPaperCircuit_producerWellFormed C hN hM

end FairDivision.FE.Hardness
