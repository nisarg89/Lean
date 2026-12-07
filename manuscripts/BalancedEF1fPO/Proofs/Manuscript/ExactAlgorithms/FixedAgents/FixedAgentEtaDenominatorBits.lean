import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaReciprocal
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaInputBits
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Exact canonical words and bit size of the FE radius denominator

The reciprocal identity makes the radius a reduced fraction with
numerator one and denominator `fixedAgentEtaDenominator`. The existing
height proof therefore bounds this *actual integer producer output*,
not merely an abstract rational expression.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The integer-only producer stores exactly the canonical rational
denominator of the manuscript's radius. -/
theorem fixedAgentEtaQ_den_eq
    {n m V : ℕ} (hn : 0 < n) :
    (fixedAgentEtaQ n m V).den =
      fixedAgentEtaDenominator n m V := by
  rw [fixedAgentEtaQ_eq_reciprocal hn]
  simpa only [one_div] using
    Rat.inv_natCast_den_of_pos
      (fixedAgentEtaDenominator_pos (m := m) (V := V) hn)

/-- The same reduced rational has canonical numerator one. -/
theorem fixedAgentEtaQ_num_eq_one
    {n m V : ℕ} (hn : 0 < n) :
    (fixedAgentEtaQ n m V).num = 1 := by
  rw [fixedAgentEtaQ_eq_reciprocal hn]
  simpa only [one_div] using
    Rat.inv_natCast_num_of_pos
      (fixedAgentEtaDenominator_pos (m := m) (V := V) hn)

/-- The reciprocal radius is exactly the three-word canonical encoding
`[0,1,D]`. -/
theorem fixedAgentEtaQ_encode_eq
    {n m V : ℕ} (hn : 0 < n) :
    Lax109476.RationalEncoding.encodeRational
      (fixedAgentEtaQ n m V) =
      [0, 1, fixedAgentEtaDenominator n m V] := by
  have hnum := fixedAgentEtaQ_num_eq_one (m := m) (V := V) hn
  have hden := fixedAgentEtaQ_den_eq (m := m) (V := V) hn
  simp [Lax109476.RationalEncoding.encodeRational, hnum, hden]

/-- The existing rational-height envelope bounds the actual natural
denominator emitted by the machine. -/
theorem fixedAgentEtaDenominator_le_commonBound
    (n m V U : ℕ) (hn : 0 < n)
    (hU : 4 ≤ U) (hnU : n ≤ U)
    (hmU : m ≤ U) (hVU : V ≤ U)
    (hDU : fixedAgentGramD n m V ≤ U) :
    fixedAgentEtaDenominator n m V ≤
      131072 * U ^ 7 := by
  have hHeight := fixedAgentEtaQ_height_of_commonBound
    n m V U hU hnU hmU hVU hDU
  have hDen := hHeight.2
  rw [fixedAgentEtaQ_den_eq hn] at hDen
  exact hDen

/-- A linear binary-size bound for the denominator, despite its large
numeric value. -/
theorem fixedAgentEtaDenominator_size_le_commonSize
    (n m V U : ℕ) (hn : 0 < n)
    (hU : 4 ≤ U) (hnU : n ≤ U)
    (hmU : m ≤ U) (hVU : V ≤ U)
    (hDU : fixedAgentGramD n m V ≤ U) :
    Nat.size (fixedAgentEtaDenominator n m V) ≤
      18 + 7 * Nat.size U := by
  have hD := fixedAgentEtaDenominator_le_commonBound
    n m V U hn hU hnU hmU hVU hDU
  have hsize := Nat.size_le_size hD
  have hpow := Lax109476Proofs.RationalSizeBounds.size_pow_le U 7
  have hshift : Nat.size (131072 * U ^ 7)=Nat.size (U ^ 7)+17 := by
    rw [show 131072=(2 : ℕ)^17 by norm_num,Nat.mul_comm,← Nat.shiftLeft_eq]
    exact Nat.size_shiftLeft (pow_ne_zero 7 (by omega : U≠0)) 17
  omega

end FairDivision.FE
