import FairDivision.Computation.Optimization.Convexity.RecoloringSignedPrefix

/-!
# Score optimality makes every recoloring prefix gain exact

The coloring improves each signed prefix. If both original allocations
maximize the perturbed score, welfare conservation leaves no room for
a strict gain in any prefix included in the score.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem pricePotential_add_le_of_pairedPrefixes {n m : ℕ}
    (p : Fin m → ℝ) (A B C D : Allocation n m)
    (hplus : ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix p A B i (t + 1) ≤ pairedPrefix p C D i (t + 1))
    (hminus : ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix (fun g => -p g) A B i (t + 1) ≤
        pairedPrefix (fun g => -p g) C D i (t + 1)) :
    pricePrefixPotential p A + pricePrefixPotential p B ≤
      pricePrefixPotential p C + pricePrefixPotential p D := by
  have hsum :
      (∑ i : Fin n, ∑ t ∈ Finset.range (m / n + 1),
        (pairedPrefix p A B i (t + 1) +
          pairedPrefix (fun g => -p g) A B i (t + 1))) ≤
      (∑ i : Fin n, ∑ t ∈ Finset.range (m / n + 1),
        (pairedPrefix p C D i (t + 1) +
          pairedPrefix (fun g => -p g) C D i (t + 1))) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro t ht
    exact add_le_add (hplus i t ht) (hminus i t ht)
  simpa [pairedPrefix, pricePrefixPotential, signedPrefixPotential,
    Finset.sum_add_distrib, add_assoc, add_left_comm, add_comm] using hsum

/-- For each agent and each prefix length used by the score, both
signed paired-prefix comparisons are equalities. -/
theorem recoloring_prefix_eq_of_score_max {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps : ℝ) (heps : 0 < eps)
    (A B : Allocation n m)
    (hA : IsScoreMax v α p eps A)
    (hB : IsScoreMax v α p eps B)
    (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (hPairs : ∀ q ∈ allPricePairs A B p,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (hCbal : IsBalanced (firstRecoloring A B C))
    (hDbal : IsBalanced (secondRecoloring A B C))
    (hW : weightedWelfare v α (integralFractional A) +
      weightedWelfare v α (integralFractional B) =
      weightedWelfare v α (integralFractional (firstRecoloring A B C)) +
      weightedWelfare v α (integralFractional (secondRecoloring A B C))) :
    ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix p A B i (t + 1) =
        pairedPrefix p (firstRecoloring A B C)
          (secondRecoloring A B C) i (t + 1) ∧
      pairedPrefix (fun g => -p g) A B i (t + 1) =
        pairedPrefix (fun g => -p g)
          (firstRecoloring A B C)
          (secondRecoloring A B C) i (t + 1) := by
  have hgain := recoloring_signedPrefix_le A B p C hItem hPairs
  have hplus : ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix p A B i (t + 1) ≤
        pairedPrefix p (firstRecoloring A B C)
          (secondRecoloring A B C) i (t + 1) := by
    intro i t _
    exact (hgain i (t + 1)).1
  have hminus : ∀ i : Fin n, ∀ t ∈ Finset.range (m / n + 1),
      pairedPrefix (fun g => -p g) A B i (t + 1) ≤
        pairedPrefix (fun g => -p g)
          (firstRecoloring A B C)
          (secondRecoloring A B C) i (t + 1) := by
    intro i t _
    exact (hgain i (t + 1)).2
  have hP := pricePotential_add_le_of_pairedPrefixes p A B
    (firstRecoloring A B C) (secondRecoloring A B C) hplus hminus
  have hPeq := pricePrefixPotential_eq_of_score_max_recoloring
    v α p eps heps A B (firstRecoloring A B C)
    (secondRecoloring A B C) hA hB hCbal hDbal hW hP
  exact pairedPrefix_eq_of_pricePotential_eq p A B
    (firstRecoloring A B C) (secondRecoloring A B C)
    hplus hminus hPeq

end FairDivision.Optimization
