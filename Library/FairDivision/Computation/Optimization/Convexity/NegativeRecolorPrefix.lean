import FairDivision.Computation.Optimization.Prices.PositiveRecolorPrefix
import FairDivision.Finite.ExactFairness.CopySignDuality

/-!
# Negative-price prefix improvement

Apply the positive-price argument to negated prices. The positive copy
list for negated prices is exactly the original negative-magnitude list.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Each agent's negative-price magnitude prefixes weakly increase
under the same sorted-pair recoloring. -/
theorem negativePrefix_le_recolored {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n)
    (hPairs : ∀ q ∈ (consecutivePairing (negativeCopyList A B p i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) :
    prefixBest (fun g => -p g) (bundle A i) k +
        prefixBest (fun g => -p g) (bundle B i) k ≤
      prefixBest (fun g => -p g)
        (bundle (firstRecoloring A B C) i) k +
      prefixBest (fun g => -p g)
        (bundle (secondRecoloring A B C) i) k := by
  have hPairs' : ∀ q ∈
      (consecutivePairing (positiveCopyList A B (fun g => -p g) i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    simpa only [← negativeCopyList_eq_positive_neg A B p i] using hPairs
  exact positivePrefix_le_recolored A B (fun g => -p g) C hC i hPairs' k

end FairDivision.Optimization
