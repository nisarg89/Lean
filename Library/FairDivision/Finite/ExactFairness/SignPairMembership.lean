import FairDivision.Finite.ExactFairness.GlobalPricePairLength

/-!
# Sign-specific ordered pairs occur in the global coloring list
-/

set_option autoImplicit false

namespace FairDivision

private theorem agentPricePairs_mem_allPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (q : CopyPair m)
    (hq : q ∈ agentPricePairs A B p i) :
    q ∈ allPricePairs A B p := by
  simp only [allPricePairs, allAgentPricePairs, List.mem_append]
  left
  exact List.mem_flatMap.mpr
    ⟨i, by simp, hq⟩

/-- Every adjacent pair of the positive list is constrained by the
common two-coloring. -/
theorem positivePricePair_mem_allPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (q : CopyPair m)
    (hq : q ∈ (consecutivePairing (positiveCopyList A B p i)).1) :
    q ∈ allPricePairs A B p := by
  apply agentPricePairs_mem_allPricePairs A B p i q
  simp [agentPricePairs, positivePricePairing, hq]

/-- Every adjacent pair of the negative-magnitude list is constrained
by the common two-coloring. -/
theorem negativePricePair_mem_allPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (q : CopyPair m)
    (hq : q ∈ (consecutivePairing (negativeCopyList A B p i)).1) :
    q ∈ allPricePairs A B p := by
  apply agentPricePairs_mem_allPricePairs A B p i q
  simp [agentPricePairs, negativePricePairing, hq]

end FairDivision
