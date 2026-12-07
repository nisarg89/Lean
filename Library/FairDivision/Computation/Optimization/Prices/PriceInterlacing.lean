import FairDivision.Computation.Optimization.Prices.PositiveInterlace
import FairDivision.Finite.ExactFairness.BalancedRecoloring
import FairDivision.Finite.ExactFairness.CopySignDuality

/-!
# Price interlacing for score-maximizing balanced allocations

The simultaneous two-coloring of item edges and sorted price pairs
produces balanced recolorings. Score optimality forces the pairwise
prefix envelope to be exact, and shifted prefix choices interlace.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Positive and negative-magnitude prefix increments interlace for
any two score maximizers. The index range contains every potentially
nonzero entry of a balanced bundle's signed profile. -/
theorem score_maximizers_price_interlace {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (p : Fin m → ℝ) (eps : ℝ) (heps : 0 < eps)
    (A B : Allocation n m)
    (hA : IsScoreMax v α p eps A)
    (hB : IsScoreMax v α p eps B) :
    ∀ i : Fin n, ∀ k ∈ Finset.range (m / n + 1),
      (prefixBest p (bundle A i) (k + 2) -
          prefixBest p (bundle A i) (k + 1) ≤
        prefixBest p (bundle B i) (k + 1) -
          prefixBest p (bundle B i) k ∧
       prefixBest p (bundle B i) (k + 2) -
          prefixBest p (bundle B i) (k + 1) ≤
        prefixBest p (bundle A i) (k + 1) -
          prefixBest p (bundle A i) k) ∧
      (prefixBest (fun g => -p g) (bundle A i) (k + 2) -
          prefixBest (fun g => -p g) (bundle A i) (k + 1) ≤
        prefixBest (fun g => -p g) (bundle B i) (k + 1) -
          prefixBest (fun g => -p g) (bundle B i) k ∧
       prefixBest (fun g => -p g) (bundle B i) (k + 2) -
          prefixBest (fun g => -p g) (bundle B i) (k + 1) ≤
        prefixBest (fun g => -p g) (bundle A i) (k + 1) -
          prefixBest (fun g => -p g) (bundle A i) k) := by
  classical
  obtain ⟨C, hItem, hPair⟩ := exists_pricePair_coloring A B p
  have hItem' (g : Fin m) :
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1 := (hItem g).1
  have hPair' (j : Fin m) :
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1 :=
    (hPair j).1
  have hCbal : IsBalanced (firstRecoloring A B C) :=
    firstRecoloring_balanced A B p hA.1 hB.1 C
      (fun g => (hItem g).1) (fun j => (hPair j).1)
  have hDbal : IsBalanced (secondRecoloring A B C) :=
    secondRecoloring_balanced A B p hA.1 hB.1 C
      (fun g => (hItem g).2) (fun j => (hPair j).2)
  have hW := recoloring_preserves_weightedWelfare v α A B C
  have hPairs (q : CopyPair m) (hq : q ∈ allPricePairs A B p) :
      (q.1 ∈ C) ↔ (q.2 ∉ C) :=
    allPricePairs_colors_opposite A B p C hPair' q hq
  have hEqAll := recoloring_prefix_eq_of_score_max
    v α p eps heps A B hA hB C hItem' hPairs hCbal hDbal hW
  intro i k hk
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
  have hNegPairs' : ∀ q ∈
      (consecutivePairing (positiveCopyList A B (fun g => -p g) i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C) := by
    simpa only [← negativeCopyList_eq_positive_neg A B p i] using hNegPairs
  constructor
  · exact positivePrefix_interlace_of_recolor_eq
      A B p C hItem' i hPosPairs k (hEqAll i k hk).1
  · exact positivePrefix_interlace_of_recolor_eq
      A B (fun g => -p g) C hItem' i hNegPairs' k (hEqAll i k hk).2

end FairDivision.Optimization
