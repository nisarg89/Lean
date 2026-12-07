import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueBound
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductIntegerTable
import Mathlib.Tactic

/-!
# Bit length of the product-scaled FE value parameter

The maximum absolute product-scaled integer entry has binary length
linear in the original rational table size. This is the value parameter
read by the counted maximum scan and fed to the exact eta producer.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The value bound computed from the product-scaled table has at most
`2+2L` binary digits, where `L` is the original entrywise rational
input size. The empty table returns one. -/
theorem fixedAgentProductValueBound_bits_le_inputBits
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    Nat.size
      (rationalTableValueBound
        (fixedAgentProductScaledValues v)) ≤
      2 + 2 * rationalTableInputBits v := by
  let K := 2 + 2 * rationalTableInputBits v
  let f : Fin n × Fin m → ℕ :=
    fun p => (fixedAgentProductIntegerValues v p.1 p.2).natAbs
  have hEntry (p : Fin n × Fin m) : f p < 2 ^ K := by
    have hs : Nat.size (f p) ≤ K := by
      have h := fixedAgentProductIntegerValues_bits_le
        v p.1 p.2
      dsimp [f, K]
      omega
    exact (Nat.lt_size_self (f p)).trans_le
      (Nat.pow_le_pow_right (by decide) hs)
  have hSup : (Finset.univ.sup f) < 2 ^ K := by
    have hle : (Finset.univ.sup f) ≤ 2 ^ K - 1 := by
      apply Finset.sup_le_iff.mpr
      intro p _
      have hp := hEntry p
      omega
    have hpow : 0 < 2 ^ K := pow_pos (by decide) _
    omega
  have hOne : 1 < 2 ^ K := by
    have hK : 1 ≤ K := by dsimp [K]; omega
    have hp : 2 ^ 1 ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by decide) hK
    norm_num at hp
    omega
  have hValue :
      rationalTableValueBound
        (fixedAgentProductScaledValues v) =
      max 1 (Finset.univ.sup f) := by
    simp [rationalTableValueBound,
      fixedAgentProductScaledValues_num_eq v, f]
  rw [hValue]
  apply Nat.size_le.mpr
  exact (max_lt_iff.mpr ⟨hOne, hSup⟩)

end FairDivision.FE
