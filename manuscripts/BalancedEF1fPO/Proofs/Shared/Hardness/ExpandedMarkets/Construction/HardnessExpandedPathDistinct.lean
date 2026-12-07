import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPath

/-!
# Distinct vertices of an expanded interpolation path

The path has a reference vertex, distinct interpolation vertices, and an
original-copy endpoint. Distinctness lets the generic finite-path lemma
charge every dual slack to the global slack sum only once per stage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The concrete expanded path visits no agent twice before and including
its original-copy endpoint. -/
theorem expandedPathAgentNat_injOn (n k T : ℕ) (hT : 0 < T)
    (i : Fin n) (a : Fin k) :
    Set.InjOn (expandedPathAgentNat n k T i a)
      (Finset.range (2 * T + 1)) := by
  intro t ht s hs hts
  have htbound : t ≤ 2 * T := by
    have h := Finset.mem_range.mp ht
    omega
  have hsbound : s ≤ 2 * T := by
    have h := Finset.mem_range.mp hs
    omega
  unfold expandedPathAgentNat at hts
  split_ifs at hts <;> try omega
  all_goals
    have hraw := (expandedAgentCode n k T).injective hts
    simp at hraw <;> omega

end FairDivision.FE.Hardness
