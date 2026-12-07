import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentExactHardness

/-! The literal ceiling arithmetic child of the checked exact-hardness parent.
Only positivity of the source's delta is used; no source-hardness assertion,
program implementation or target conclusion is assumed. -/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness

/-- The fixed paper ceiling supplies its actual positive quota and scaling
inequality for every positive number of agents. -/
theorem ceiling_arithmetic (f : Polynomial ℚ)
    (hδ : ∀ n : ℕ, 0 < n → 0 < delta f n) : CeilingArithmetic f := by
  constructor
  · intro n hn
    change 0 < ⌈4 * (n : ℚ) / delta f n⌉₊
    exact Nat.ceil_pos.mpr (div_pos
      (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) (hδ n hn))
  · intro n hn
    have hceil : 4 * (n : ℚ) / delta f n ≤ (copies f n : ℚ) :=
      Nat.le_ceil _
    have hlarge : 4 * (n : ℚ) ≤ delta f n * (copies f n : ℚ) := by
      calc
        _ ≤ (copies f n : ℚ) * delta f n := (div_le_iff₀ (hδ n hn)).mp hceil
        _ = _ := mul_comm _ _
    exact_mod_cast hlarge

end FEBlueprint.CurrentExactHardness

#print axioms FEBlueprint.CurrentExactHardness.ceiling_arithmetic
