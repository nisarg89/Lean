import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaEnvelopeBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaNumericFit
import Mathlib.Tactic

/-!
# Uniform numeric majorant for all eta arithmetic subterms

For positive agent count, a single coarse natural `T` contains the
input parameters and the final eta denominator. Every one of the 23
fixed arithmetic intermediates is at most `1000*T^6`. This is the
arithmetic step toward a polynomial bit bound for the physical RAM
base.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A coarse numerical envelope for the three input parameters and
actual eta denominator. -/
def fixedAgentEtaTermBase (n m V : ℕ) : ℕ :=
  100 + n + m + V + fixedAgentEtaDenominator n m V

/-- The factorial/power Gram factor is contained in the final
positive eta denominator. -/
theorem fixedAgentGramD_le_etaDenominator
    {n m V : ℕ} (hn : 0 < n) :
    fixedAgentGramD n m V ≤
      fixedAgentEtaDenominator n m V := by
  have hF : 1 ≤ fixedAgentEtaRhoFactor n m V := by
    unfold fixedAgentEtaRhoFactor
    omega
  have hPrefix :
      1 ≤ 32 * n * fixedAgentEtaRhoFactor n m V *
        (m + 1) := by
    exact _root_.one_le_mul
      (_root_.one_le_mul
        (_root_.one_le_mul (by omega : 1 ≤ 32)
          (by omega : 1 ≤ n)) hF)
      (by omega : 1 ≤ m + 1)
  calc
    fixedAgentGramD n m V =
        1 * fixedAgentGramD n m V := by omega
    _ ≤ (32 * n * fixedAgentEtaRhoFactor n m V *
        (m + 1)) * fixedAgentGramD n m V :=
      Nat.mul_le_mul_right _ hPrefix
    _ = fixedAgentEtaDenominator n m V := by
      simp [fixedAgentEtaDenominator, Nat.mul_assoc]

/-- Every named intermediate in the exact eta circuit is bounded by a
fixed-degree expression in its input and final denominator. -/
theorem fixedAgentEtaCircuitTerms_le_coarse
    {n m V : ℕ} (hn : 0 < n) :
    ∀ t ∈ fixedAgentEtaCircuitTerms n m V,
      t ≤ 1000 * (fixedAgentEtaTermBase n m V) ^ 6 := by
  let T := fixedAgentEtaTermBase n m V
  let D := fixedAgentEtaDenominator n m V
  let z := fixedAgentEtaInner m V
  let A := fixedAgentEtaOuter n m V
  let F := fixedAgentEtaRhoFactor n m V
  have hT : 100 ≤ T := by
    dsimp [T, fixedAgentEtaTermBase]
    omega
  have hTOne : 1 ≤ T := by omega
  have hnT : n ≤ T := by
    dsimp [T, fixedAgentEtaTermBase]
    omega
  have hmT : m ≤ T := by
    dsimp [T, fixedAgentEtaTermBase]
    omega
  have hVT : V ≤ T := by
    dsimp [T, fixedAgentEtaTermBase]
    omega
  have hDT : D ≤ T := by
    dsimp [T, D, fixedAgentEtaTermBase]
    omega
  have hn1T : n + 1 ≤ T := by
    dsimp [T, fixedAgentEtaTermBase]
    omega
  have hm1T : m + 1 ≤ T := by
    dsimp [T, fixedAgentEtaTermBase]
    omega
  have hV1T : V + 1 ≤ T := by
    dsimp [T, fixedAgentEtaTermBase]
    omega
  have hT2 : T ^ 2 ≤ T ^ 6 :=
    Nat.pow_le_pow_right hTOne (by omega)
  have hT3 : T ^ 3 ≤ T ^ 6 :=
    Nat.pow_le_pow_right hTOne (by omega)
  have hT4 : T ^ 4 ≤ T ^ 6 :=
    Nat.pow_le_pow_right hTOne (by omega)
  have hT5 : T ^ 5 ≤ T ^ 6 :=
    Nat.pow_le_pow_right hTOne (by omega)
  have hT1 : T ≤ T ^ 6 := by
    simpa using (Nat.pow_le_pow_right hTOne
      (show 1 ≤ 6 by omega))
  have hMVT : m * V ≤ T ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hmT hVT
  have hZT : z ≤ 3 * T ^ 2 := by
    dsimp [z, fixedAgentEtaInner]
    have hT2pos : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hTOne
    omega
  have hZSquare : z * z ≤ 9 * T ^ 4 := by
    have h := Nat.mul_le_mul hZT hZT
    nlinarith [h]
  have hBaseProduct :
      (n + 1) * (z * z) ≤ 9 * T ^ 5 := by
    have h := Nat.mul_le_mul hn1T hZSquare
    nlinarith [h]
  have h2n4 : 2 * n + 4 ≤ 3 * T := by omega
  have hOuterFirst : (2 * n + 4) * n ≤ 3 * T ^ 2 := by
    have h := Nat.mul_le_mul h2n4 hnT
    nlinarith [h]
  have hOuterSecond :
      (2 * n + 4) * n * m ≤ 3 * T ^ 3 := by
    have h := Nat.mul_le_mul hOuterFirst hmT
    nlinarith [h]
  have hAT : A ≤ 3 * T ^ 4 := by
    have h := Nat.mul_le_mul hOuterSecond hV1T
    simpa [A, fixedAgentEtaOuter,
      pow_succ, Nat.mul_assoc] using h
  have hFT : F ≤ 13 * T ^ 4 := by
    change 4 * A + 5 ≤ 13 * T ^ 4
    have hT4pos : 5 ≤ T ^ 4 := by
      have hpow : 100 ^ 4 ≤ T ^ 4 :=
        Nat.pow_le_pow_left hT 4
      norm_num at hpow
      omega
    omega
  have h32nF : 32 * n * F ≤ 416 * T ^ 5 := by
    have h := Nat.mul_le_mul hnT hFT
    nlinarith [h]
  have hPrefix : 32 * n * F * (m + 1) ≤
      416 * T ^ 6 := by
    have h := Nat.mul_le_mul h32nF hm1T
    nlinarith [h]
  have hGram : fixedAgentGramD n m V ≤ T :=
    (fixedAgentGramD_le_etaDenominator hn).trans hDT
  have hFit := fixedAgentEta_numericFit_of_den_lt
    (D + 1) n m V hn (by omega : D < D + 1)
  have hBase : fixedAgentEtaPowerBase n m V ≤ T := by
    have hb : fixedAgentEtaPowerBase n m V ≤ D := by
      omega
    exact hb.trans hDT
  have hFact : (n + 1).factorial ≤ T := by
    have hf : (n + 1).factorial ≤ D := by omega
    exact hf.trans hDT
  have hPower : fixedAgentEtaPowerBase n m V ^ (n + 1) ≤ T := by
    have hp : fixedAgentEtaPowerBase n m V ^ (n + 1) ≤ D := by
      omega
    exact hp.trans hDT
  intro t ht
  change t ≤ 1000 * T ^ 6
  dsimp only [z, A, F, D] at hZT hZSquare hBaseProduct hAT hFT h32nF hPrefix hDT
  simp only [fixedAgentEtaCircuitTerms,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals omega

end FairDivision.FE
