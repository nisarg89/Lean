import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaTermMagnitude
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Polynomial binary size of the fixed eta arithmetic envelope

The fixed 23-term sum has no hidden growing expression depth. Each term
is bounded by a sixth power of a sum of the input parameters and final
eta denominator. This yields a linear bound in their binary lengths,
which can then be composed with the original FE rational-input bounds.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The coarse numerical base has binary size bounded by the sum of
its four variable constituents' binary sizes. -/
theorem fixedAgentEtaTermBase_size_le
    (n m V : ℕ) :
    Nat.size (fixedAgentEtaTermBase n m V) ≤
      12 + Nat.size n + Nat.size m + Nat.size V +
        Nat.size (fixedAgentEtaDenominator n m V) := by
  let a := 100 + n
  let b := a + m
  let c := b + V
  have h1 := Lax109476Proofs.RationalSizeBounds.size_add_le 100 n
  have h2 := Lax109476Proofs.RationalSizeBounds.size_add_le a m
  have h3 := Lax109476Proofs.RationalSizeBounds.size_add_le b V
  have h4 := Lax109476Proofs.RationalSizeBounds.size_add_le c
    (fixedAgentEtaDenominator n m V)
  have h100 : Nat.size 100 = 7 := by decide
  change Nat.size (c + fixedAgentEtaDenominator n m V) ≤ _
  dsimp [c, b, a] at h2 h3 h4 ⊢
  omega

/-- The sum of all eta arithmetic subterms has polynomial binary
length. The coefficient is deliberately coarse and independent of
both the agent and item counts. -/
theorem fixedAgentEtaCircuitEnvelope_size_le
    {n m V : ℕ} (hn : 0 < n) :
    Nat.size (fixedAgentEtaCircuitEnvelope n m V) ≤
      2000 + 140 *
        (Nat.size n + Nat.size m + Nat.size V +
          Nat.size (fixedAgentEtaDenominator n m V)) := by
  let T := fixedAgentEtaTermBase n m V
  let K := Nat.size (1000 * T ^ 6)
  have hTermMagnitude :=
    fixedAgentEtaCircuitTerms_le_coarse (n := n) (m := m) (V := V) hn
  have hTerms : ∀ t ∈ fixedAgentEtaCircuitTerms n m V,
      Nat.size t ≤ K := by
    intro t ht
    exact Nat.size_le_size (hTermMagnitude t ht)
  have hEnvelope := fixedAgentEtaCircuitEnvelope_size_le_of_terms
    n m V K hTerms
  have hMul := Lax109476Proofs.RationalSizeBounds.size_mul_le
    1000 (T ^ 6)
  have hPow := Lax109476Proofs.RationalSizeBounds.size_pow_le T 6
  have hT := fixedAgentEtaTermBase_size_le n m V
  have h1000 : Nat.size 1000 = 10 := by decide
  dsimp [K, T] at *
  omega

end FairDivision.FE
