import FairDivision.Computation.Optimization.Convexity.NegativeRecolorPrefix
import FairDivision.Computation.Optimization.Convexity.ScoreRecoloringEquality
import FairDivision.Finite.ExactFairness.SignPairMembership

/-!
# Signed prefix inequalities for a global item-copy coloring

Each positive or negative local ordered pair occurs in the global pair
list. Its color split therefore supplies the prefix improvement for
both price signs, simultaneously for every agent and every length.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem recoloring_signedPrefix_le {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (hPairs : ∀ q ∈ allPricePairs A B p,
      (q.1 ∈ C) ↔ (q.2 ∉ C)) :
    ∀ i : Fin n, ∀ k : ℕ,
      pairedPrefix p A B i k ≤
        pairedPrefix p (firstRecoloring A B C)
          (secondRecoloring A B C) i k ∧
      pairedPrefix (fun g => -p g) A B i k ≤
        pairedPrefix (fun g => -p g)
          (firstRecoloring A B C)
          (secondRecoloring A B C) i k := by
  intro i k
  have hPosPairs : ∀ q ∈
      (consecutivePairing (positiveCopyList A B p i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    intro q hq
    exact hPairs q (positivePricePair_mem_allPricePairs A B p i q hq)
  have hNegPairs : ∀ q ∈
      (consecutivePairing (negativeCopyList A B p i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    intro q hq
    exact hPairs q (negativePricePair_mem_allPricePairs A B p i q hq)
  constructor
  · exact positivePrefix_le_recolored A B p C hC i hPosPairs k
  · exact negativePrefix_le_recolored A B p C hC i hNegPairs k

end FairDivision.Optimization
