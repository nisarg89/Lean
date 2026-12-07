import FairDivision.Finite.ExactFairness.PricePairOpposite
import FairDivision.Finite.ExactFairness.PairColorCounts
import FairDivision.Finite.ExactFairness.AgentPairPerm

/-!
# Color counts of one agent's copies

The local pair partition gives one copy of each color per complete
pair, plus at most one remainder.
-/

set_option autoImplicit false

namespace FairDivision

private theorem agentPair_mem_allPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (i : Fin n) (q : CopyPair m)
    (hq : q ∈ agentPricePairs A B p i) :
    q ∈ allPricePairs A B p := by
  have hlocal : q ∈ allAgentPricePairs A B p := by
    apply List.mem_flatMap.mpr
    exact ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hq⟩
  exact List.mem_append.mpr (Or.inl hlocal)

/-- Each agent owns one selected copy per local pair, plus its
possible selected remainder. -/
theorem agentCopyList_countP_mem {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1)
    (i : Fin n) :
    (agentCopyList A B p i).countP (· ∈ C) =
      (agentPricePairs A B p i).length +
        (agentPriceRemainder A B p i).toList.countP (· ∈ C) := by
  classical
  have hlocal : ∀ q ∈ agentPricePairs A B p i,
      (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    intro q hq
    exact allPricePairs_colors_opposite A B p C hC q
      (agentPair_mem_allPricePairs A B p i q hq)
  have hpair := flattenPairs_countP_mem C (agentPricePairs A B p i) hlocal
  have hperm := (agentPricePairs_perm_agentCopyList A B p i).countP_eq
    (fun x => decide (x ∈ C))
  simpa only [List.countP_append, hpair] using hperm.symm

/-- The same count holds for copies outside the selected color. -/
theorem agentCopyList_countP_not_mem {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1)
    (i : Fin n) :
    (agentCopyList A B p i).countP (· ∉ C) =
      (agentPricePairs A B p i).length +
        (agentPriceRemainder A B p i).toList.countP (· ∉ C) := by
  classical
  have hlocal : ∀ q ∈ agentPricePairs A B p i,
      (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    intro q hq
    exact allPricePairs_colors_opposite A B p C hC q
      (agentPair_mem_allPricePairs A B p i q hq)
  have hpair := flattenPairs_countP_not_mem C (agentPricePairs A B p i) hlocal
  have hperm := (agentPricePairs_perm_agentCopyList A B p i).countP_eq
    (fun x => decide (x ∉ C))
  simpa only [List.countP_append, hpair] using hperm.symm

end FairDivision
