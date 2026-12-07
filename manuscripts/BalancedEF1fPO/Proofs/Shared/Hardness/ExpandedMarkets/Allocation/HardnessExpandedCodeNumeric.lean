import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCoding
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyIndexCore
import Mathlib.Tactic

/-!
# Numeric blocks of the explicit expanded-market finite coding

The fixed physical producer scans natural row and column indices. The
explicit `Fin` equivalences put each named population in consecutive
intervals and use row-major product coding within each population.
These equations are the finite-index bridge to the RAM branches.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An original agent copy occupies the first `nk` rows. -/
theorem expandedAgentCode_original_val
    {n k T : ℕ} (i : Fin n) (c : Fin k) :
    ((expandedAgentCode n k T)
      (.inl (.inl (i, c)))).val = k * i.val + c.val := by
  simp [expandedAgentCode, expandedAgentRawCode,
    finProdFinEquiv, finSumFinEquiv,
    Fin.castAdd, Fin.natAdd] <;> omega

/-- A reference agent copy occupies the second `nk` rows. -/
theorem expandedAgentCode_reference_val
    {n k T : ℕ} (i : Fin n) (c : Fin k) :
    ((expandedAgentCode n k T)
      (.inl (.inr (i, c)))).val =
        n * k + k * i.val + c.val := by
  simp [expandedAgentCode, expandedAgentRawCode,
    finProdFinEquiv, finSumFinEquiv,
    Fin.castAdd, Fin.natAdd] <;> omega

/-- Interpolation rows follow both copy populations. -/
theorem expandedAgentCode_interpolation_val
    {n k T : ℕ} (i : Fin n)
    (t : Fin (2 * T - 1)) :
    ((expandedAgentCode n k T)
      (.inr (i, t))).val =
        2 * n * k + (2 * T - 1) * i.val + t.val := by
  simp [expandedAgentCode, expandedAgentRawCode,
    finProdFinEquiv, finSumFinEquiv,
    Fin.castAdd, Fin.natAdd, Nat.mul_assoc, Nat.two_mul, Nat.add_mul] <;> omega

/-- Original good copies occupy the first `nk` columns. -/
theorem expandedGoodCode_original_val
    {n k T d : ℕ} (h : Fin n) (c : Fin k) :
    ((expandedGoodCode n k T d)
      (.inl (.inl (h, c)))).val =
        k * h.val + c.val := by
  simp [expandedGoodCode, expandedGoodRawCode,
    finProdFinEquiv, finSumFinEquiv,
    Fin.castAdd, Fin.natAdd] <;> omega

/-- Universal goods follow the original good copies. -/
theorem expandedGoodCode_universal_val
    {n k T d : ℕ}
    (z : Fin (universalGoodCount n k d)) :
    ((expandedGoodCode n k T d)
      (.inl (.inr z))).val = n * k + z.val := by
  simp [expandedGoodCode, expandedGoodRawCode,
    finProdFinEquiv, finSumFinEquiv,
    Fin.castAdd, Fin.natAdd] <;> omega

/-- All-zero goods occupy the final columns. -/
theorem expandedGoodCode_zero_val
    {n k T d : ℕ}
    (z : Fin (zeroGoodCount n k T d)) :
    ((expandedGoodCode n k T d)
      (.inr z)).val =
        n * k + universalGoodCount n k d + z.val := by
  simp [expandedGoodCode, expandedGoodRawCode,
    finProdFinEquiv, finSumFinEquiv,
    Fin.castAdd, Fin.natAdd] <;> omega


end FairDivision.FE.Hardness
