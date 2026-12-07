import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentRationalParameters
import Mathlib.Tactic

/-!
# One-denominator form of the manuscript's explicit FE radius

For a positive agent count, the second branch of the manuscript's
explicit minimum is always smaller. Algebra then expresses the radius
as the reciprocal of a positive natural integer. This is exactly the
same rational radius, and it permits a short integer-only RAM producer.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The integer factor created by clearing the quarter in `rho`. -/
def fixedAgentEtaRhoFactor (n m V : ℕ) : ℕ :=
  4 * ((2 * n + 4) * n * m * (V + 1)) + 5

/-- The full positive denominator of the explicit radius. -/
def fixedAgentEtaDenominator (n m V : ℕ) : ℕ :=
  32 * n * fixedAgentEtaRhoFactor n m V *
    (m + 1) * fixedAgentGramD n m V

theorem fixedAgentEtaDenominator_pos
    {n m V : ℕ} (hn : 0 < n) :
    0 < fixedAgentEtaDenominator n m V := by
  have hGram : 0 < fixedAgentGramD n m V := by
    unfold fixedAgentGramD
    positivity
  unfold fixedAgentEtaDenominator fixedAgentEtaRhoFactor
  positivity

private theorem fixedAgentRhoQ_reciprocal
    {n m V : ℕ} (hn : 0 < n) :
    fixedAgentRhoQ n m V =
      1 / ((4 * n * fixedAgentEtaRhoFactor n m V : ℕ) : ℚ) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hFactor : (0 : ℚ) <
      fixedAgentEtaRhoFactor n m V := by
    exact_mod_cast (by
      unfold fixedAgentEtaRhoFactor
      omega : 0 < fixedAgentEtaRhoFactor n m V)
  unfold fixedAgentRhoQ fixedAgentEtaRhoFactor
  push_cast
  field_simp
  ring

private theorem fixedAgentEtaSecond_reciprocal
    {n m V : ℕ} (hn : 0 < n) :
    fixedAgentRhoQ n m V /
      (8 * ((m : ℚ) + 1) * (fixedAgentGramD n m V : ℚ)) =
    1 / (fixedAgentEtaDenominator n m V : ℚ) := by
  rw [fixedAgentRhoQ_reciprocal hn]
  unfold fixedAgentEtaDenominator
  push_cast
  field_simp
  ring

private theorem fixedAgentEtaDenominator_ge_first
    {n m V : ℕ} (hn : 0 < n) :
    16 * (m + 1) ≤ fixedAgentEtaDenominator n m V := by
  have hGram : 1 ≤ fixedAgentGramD n m V := by
    have h : 0 < fixedAgentGramD n m V := by
      unfold fixedAgentGramD
      positivity
    omega
  have hFactor : 1 ≤ fixedAgentEtaRhoFactor n m V := by
    unfold fixedAgentEtaRhoFactor
    omega
  have hProd :
      1 ≤ n * fixedAgentEtaRhoFactor n m V *
        fixedAgentGramD n m V := by
    exact _root_.one_le_mul (_root_.one_le_mul hn hFactor) hGram
  have hBase :
      16 ≤ 32 * (n * fixedAgentEtaRhoFactor n m V *
        fixedAgentGramD n m V) := by omega
  have h := Nat.mul_le_mul_right (m + 1) hBase
  simpa [fixedAgentEtaDenominator,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- The explicit radius can be produced as a canonical `(0,1,D)`
rational triple from integer parameters alone. -/
theorem fixedAgentEtaQ_eq_reciprocal
    {n m V : ℕ} (hn : 0 < n) :
    fixedAgentEtaQ n m V =
      1 / (fixedAgentEtaDenominator n m V : ℚ) := by
  have hFirst : (0 : ℚ) < 16 * ((m : ℚ) + 1) := by
    positivity
  have hSecond : (0 : ℚ) <
      (fixedAgentEtaDenominator n m V : ℚ) := by
    exact_mod_cast fixedAgentEtaDenominator_pos hn
  have hLe :
      1 / (fixedAgentEtaDenominator n m V : ℚ) ≤
        1 / (16 * ((m : ℚ) + 1)) := by
    apply (div_le_div_iff₀ hSecond hFirst).2
    norm_num
    exact_mod_cast fixedAgentEtaDenominator_ge_first hn
  unfold fixedAgentEtaQ
  rw [fixedAgentEtaSecond_reciprocal hn]
  simpa using min_eq_right hLe

end FairDivision.FE
