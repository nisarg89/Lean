import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaExpressionFit
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Fixed-term reduction for the eta-circuit word width

The arithmetic envelope is a sum of a fixed number of named natural
intermediates. This module proves a generic sum bit-size bound and
reduces the envelope's polynomial size to one uniform bit bound on
those intermediates. The latter numeric majorant is still to be
instantiated from the original rational input.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every positive arithmetic subterm in the eta producer. -/
def fixedAgentEtaCircuitTerms (n m V : ℕ) : List ℕ :=
  [(n + 1), (m + 1), (V + 1),
    (m * V), (2 * (m * V)),
    fixedAgentEtaInner m V,
    fixedAgentEtaInner m V * fixedAgentEtaInner m V,
    (n + 1) * (fixedAgentEtaInner m V *
      fixedAgentEtaInner m V),
    fixedAgentEtaPowerBase n m V,
    (2 * n), (2 * n + 4),
    (2 * n + 4) * n,
    (2 * n + 4) * n * m,
    fixedAgentEtaOuter n m V,
    4 * fixedAgentEtaOuter n m V,
    fixedAgentEtaRhoFactor n m V,
    32 * n,
    32 * n * fixedAgentEtaRhoFactor n m V,
    32 * n * fixedAgentEtaRhoFactor n m V * (m + 1),
    (n + 1).factorial,
    fixedAgentEtaPowerBase n m V ^ (n + 1),
    fixedAgentGramD n m V,
    fixedAgentEtaDenominator n m V]

theorem fixedAgentEtaCircuitTerms_length (n m V : ℕ) :
    (fixedAgentEtaCircuitTerms n m V).length = 23 := by
  rfl

theorem fixedAgentEtaCircuitEnvelope_eq_sum
    (n m V : ℕ) :
    fixedAgentEtaCircuitEnvelope n m V =
      100 + (fixedAgentEtaCircuitTerms n m V).sum := by
  simp [fixedAgentEtaCircuitEnvelope,
    fixedAgentEtaCircuitTerms, List.sum_cons,
    Nat.add_assoc]

/-- Binary length of a finite natural sum is at most the sum of the
individual binary lengths plus one carry bit per entry. -/
theorem fixedAgentNatSize_sum_le (xs : List ℕ) :
    Nat.size xs.sum ≤
      xs.length + (xs.map Nat.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hAdd := Lax109476Proofs.RationalSizeBounds.size_add_le
        x xs.sum
      simp only [List.sum_cons, List.length_cons,
        List.map_cons, List.sum_cons]
      omega

private theorem fixedAgentNatSize_map_sum_le
    (xs : List ℕ) (K : ℕ)
    (h : ∀ t ∈ xs, Nat.size t ≤ K) :
    (xs.map Nat.size).sum ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : Nat.size x ≤ K := h x (by simp)
      have htail : ∀ t ∈ xs, Nat.size t ≤ K := by
        intro t ht
        exact h t (by simp [ht])
      have hsum := ih htail
      simp only [List.map_cons, List.sum_cons,
        List.length_cons, Nat.add_mul, one_mul]
      omega

/-- A single size cap for each of the fixed 23 terms gives an explicit
linear envelope-size cap. -/
theorem fixedAgentEtaCircuitEnvelope_size_le_of_terms
    (n m V K : ℕ)
    (hTerms : ∀ t ∈ fixedAgentEtaCircuitTerms n m V,
      Nat.size t ≤ K) :
    Nat.size (fixedAgentEtaCircuitEnvelope n m V) ≤
      31 + 23 * K := by
  rw [fixedAgentEtaCircuitEnvelope_eq_sum]
  have hAdd := Lax109476Proofs.RationalSizeBounds.size_add_le
    100 (fixedAgentEtaCircuitTerms n m V).sum
  have hSum := fixedAgentNatSize_sum_le
    (fixedAgentEtaCircuitTerms n m V)
  have hEach := fixedAgentNatSize_map_sum_le
    (fixedAgentEtaCircuitTerms n m V) K hTerms
  rw [fixedAgentEtaCircuitTerms_length] at hSum hEach
  have hHundred : Nat.size 100 = 7 := by decide
  omega

end FairDivision.FE
