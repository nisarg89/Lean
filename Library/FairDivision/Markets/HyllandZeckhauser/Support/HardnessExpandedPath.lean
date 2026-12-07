import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCoding

/-!
# Explicit path from a reference row to an original-copy row

For each source type and copy, the expanded market has a reference
agent, `2T-1` interpolation agents, and an original agent. This finite
path gives the actual agent indices used by the manuscript's adjacent
spending comparisons. The later stage theorems will prove its precise
valuation increments.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Index `0` is the additional reference agent, indices
`1,...,2T-1` are interpolation agents, and indices `2T` onward are
the original copy. Values beyond `2T` are clamped to the endpoint so
that existing stage lemmas can use a function on `ℕ`. -/
def expandedPathAgentNat (n k T : ℕ)
    (i : Fin n) (c : Fin k) (t : ℕ) :
    Fin (expandedAgentCount n k T) :=
  if hzero : t = 0 then
    expandedAgentCode n k T (Sum.inl (Sum.inr (i, c)))
  else if hmiddle : t < 2 * T then
    expandedAgentCode n k T
      (Sum.inr (i, ⟨t - 1, by omega⟩))
  else
    expandedAgentCode n k T (Sum.inl (Sum.inl (i, c)))

/-- The path begins at the additional reference valuation. -/
theorem expandedPathAgentNat_zero (n k T : ℕ)
    (i : Fin n) (c : Fin k) :
    expandedPathAgentNat n k T i c 0 =
      expandedAgentCode n k T (Sum.inl (Sum.inr (i, c))) := by
  simp [expandedPathAgentNat]

/-- The path ends at the corresponding original-copy valuation. -/
theorem expandedPathAgentNat_end (n k T : ℕ)
    (hT : 0 < T) (i : Fin n) (c : Fin k) :
    expandedPathAgentNat n k T i c (2 * T) =
      expandedAgentCode n k T (Sum.inl (Sum.inl (i, c))) := by
  have hnonzero : 2 * T ≠ 0 := by omega
  simp [expandedPathAgentNat, hnonzero]

/-- Every strict interior path index is one of the named interpolation
agents, with the expected zero-based interpolation index. -/
theorem expandedPathAgentNat_interior (n k T : ℕ)
    (i : Fin n) (c : Fin k) (t : ℕ)
    (ht0 : 0 < t) (htend : t < 2 * T) :
    expandedPathAgentNat n k T i c t =
      expandedAgentCode n k T
        (Sum.inr (i, ⟨t - 1, by omega⟩)) := by
  have hzero : t ≠ 0 := Nat.ne_of_gt ht0
  simp [expandedPathAgentNat, hzero, htend]

end FairDivision.FE.Hardness
