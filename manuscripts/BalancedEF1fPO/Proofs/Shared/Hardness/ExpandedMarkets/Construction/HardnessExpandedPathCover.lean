import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPath

/-!
# Every expanded agent lies on a reference-to-original path

Original and added reference agents use their named copy index. An
interpolation agent may use any copy index; the reduction assumes at
least one copy. This is the finite coding bridge needed to extend path
spending estimates from endpoints to all expanded-market agents.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every concrete expanded agent is a vertex of one of the manuscript's
reference-to-original interpolation paths. -/
theorem expandedAgent_exists_pathVertex (n k T : ℕ)
    (hk : 0 < k) (hT : 0 < T)
    (j : Fin (expandedAgentCount n k T)) :
    ∃ (i : Fin n) (c : Fin k) (t : ℕ),
      t ≤ 2 * T ∧ expandedPathAgentNat n k T i c t = j := by
  let a := (expandedAgentCode n k T).symm j
  have hcode : expandedAgentCode n k T a = j :=
    (expandedAgentCode n k T).apply_symm_apply j
  rcases a with (a | a)
  · rcases a with (a | a)
    · rcases a with ⟨i, c⟩
      refine ⟨i, c, 2 * T, le_refl _, ?_⟩
      rw [expandedPathAgentNat_end n k T hT i c]
      exact hcode
    · rcases a with ⟨i, c⟩
      refine ⟨i, c, 0, by omega, ?_⟩
      rw [expandedPathAgentNat_zero]
      exact hcode
  · rcases a with ⟨i, t⟩
    let c : Fin k := ⟨0, hk⟩
    have ht0 : 0 < t.val + 1 := by omega
    have htend : t.val + 1 < 2 * T := by
      have ht := t.isLt
      omega
    refine ⟨i, c, t.val + 1, by omega, ?_⟩
    rw [expandedPathAgentNat_interior n k T i c (t.val + 1) ht0 htend]
    simpa [c] using hcode

end FairDivision.FE.Hardness
