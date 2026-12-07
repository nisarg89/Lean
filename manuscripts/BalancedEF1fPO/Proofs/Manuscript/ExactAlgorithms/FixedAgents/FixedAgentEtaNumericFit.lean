import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaProducerCore
import Mathlib.Tactic

/-!
# All loop values fit when the final eta denominator fits

The factorial and power loops use positive factors. Consequently each
partial product, their final values, the power base, and the loop limit
are no larger than the final explicit eta denominator up to the fixed
factor 32. This converts one denominator word bound into the numeric
premises of the pinned counted loops. The remaining expression-evaluation
premises are handled separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every numeric loop parameter is covered by one final-denominator
word bound. -/
theorem fixedAgentEta_numericFit_of_den_lt
    (B n m V : ℕ) (hn : 0 < n)
    (hDenB : fixedAgentEtaDenominator n m V < B) :
    1 < B ∧
    n + 1 < B ∧
    (n + 1).factorial < B ∧
    1 ≤ fixedAgentEtaPowerBase n m V ∧
    fixedAgentEtaPowerBase n m V < B ∧
    fixedAgentEtaPowerBase n m V ^ (n + 1) < B := by
  let base := fixedAgentEtaPowerBase n m V
  let F := fixedAgentEtaRhoFactor n m V
  let G := fixedAgentGramD n m V
  let C := 32 * n * F * (m + 1)
  have hF : 1 ≤ F := by
    dsimp [F, fixedAgentEtaRhoFactor]
    omega
  have hBase : 1 ≤ base := by
    dsimp [base, fixedAgentEtaPowerBase]
    omega
  have hFact : 1 ≤ (n + 1).factorial := Nat.factorial_pos _
  have hPow : 1 ≤ base ^ (n + 1) :=
    Nat.one_le_pow (n + 1) base hBase
  have hG : G = (n + 1).factorial * base ^ (n + 1) := by
    simpa [G, base] using fixedAgentGramD_factor_power n m V
  have hGOne : 1 ≤ G := by
    rw [hG]
    exact _root_.one_le_mul hFact hPow
  have hCOne : 1 ≤ C := by
    dsimp [C]
    exact _root_.one_le_mul
      (_root_.one_le_mul
        (_root_.one_le_mul (by omega : 1 ≤ 32)
          (by omega : 1 ≤ n)) hF)
      (by omega : 1 ≤ m + 1)
  have hDen : fixedAgentEtaDenominator n m V = C * G := rfl
  have hGLeD : G ≤ fixedAgentEtaDenominator n m V := by
    rw [hDen]
    calc
      G = 1 * G := by omega
      _ ≤ C * G := Nat.mul_le_mul_right G hCOne
  have hFactLeG : (n + 1).factorial ≤ G := by
    rw [hG]
    calc
      (n + 1).factorial = (n + 1).factorial * 1 := by omega
      _ ≤ (n + 1).factorial * base ^ (n + 1) :=
        Nat.mul_le_mul_left _ hPow
  have hPowerLeG : base ^ (n + 1) ≤ G := by
    rw [hG]
    calc
      base ^ (n + 1) = 1 * base ^ (n + 1) := by omega
      _ ≤ (n + 1).factorial * base ^ (n + 1) :=
        Nat.mul_le_mul_right _ hFact
  have hBaseLePower : base ≤ base ^ (n + 1) := by
    calc
      base = base ^ 1 := by simp
      _ ≤ base ^ (n + 1) :=
        Nat.pow_le_pow_right hBase (by omega)
  have hLimitLeC : n + 1 ≤ C := by
    have h32 : n + 1 ≤ 32 * n := by omega
    have hRest : 1 ≤ F * (m + 1) :=
      _root_.one_le_mul hF (by omega)
    calc
      n + 1 ≤ 32 * n := h32
      _ = (32 * n) * 1 := by omega
      _ ≤ (32 * n) * (F * (m + 1)) :=
        Nat.mul_le_mul_left _ hRest
      _ = C := by simp [C, Nat.mul_assoc]
  have hLimitLeD : n + 1 ≤ fixedAgentEtaDenominator n m V := by
    rw [hDen]
    exact hLimitLeC.trans (by
      calc
        C = C * 1 := by omega
        _ ≤ C * G := Nat.mul_le_mul_left C hGOne)
  have hOne : 1 < B := by
    have hPos := fixedAgentEtaDenominator_pos (n := n) (m := m) (V := V) hn
    omega
  exact ⟨hOne, hLimitLeD.trans_lt hDenB,
    (hFactLeG.trans hGLeD).trans_lt hDenB,
    hBase, (hBaseLePower.trans
      (hPowerLeG.trans hGLeD)).trans_lt hDenB,
    (hPowerLeG.trans hGLeD).trans_lt hDenB⟩

end FairDivision.FE
