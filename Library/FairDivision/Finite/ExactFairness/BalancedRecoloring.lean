import FairDivision.Finite.ExactFairness.SecondRecoloredBalanced
import FairDivision.Finite.ExactFairness.RecolorWelfareConservation

/-!
# A balanced welfare-preserving two-color recoloring

The simultaneous transversal of item edges and price pairs produces
balanced allocations whose total weighted welfare agrees exactly with
the original pair. The sorted-price prefix comparison is a separate
lemma downstream.
-/

set_option autoImplicit false

namespace FairDivision

/-- Any two balanced allocations admit two balanced recolorings that
preserve their combined weighted welfare. The color also splits every
ordered price pair. -/
theorem exists_balanced_welfare_preserving_recoloring {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A B : Allocation n m) (p : Fin m → ℝ)
    (hA : IsBalanced A) (hB : IsBalanced B) :
    ∃ C : Finset (CopyVertex m),
      IsBalanced (firstRecoloring A B C) ∧
      IsBalanced (secondRecoloring A B C) ∧
      Optimization.weightedWelfare v α (integralFractional A) +
        Optimization.weightedWelfare v α (integralFractional B) =
      Optimization.weightedWelfare v α
        (integralFractional (firstRecoloring A B C)) +
        Optimization.weightedWelfare v α
        (integralFractional (secondRecoloring A B C)) ∧
      ∀ q ∈ allPricePairs A B p,
        (q.1 ∈ C) ↔ (q.2 ∉ C) := by
  obtain ⟨C, hItem, hPair⟩ := exists_pricePair_coloring A B p
  refine ⟨C, ?_, ?_, recoloring_preserves_weightedWelfare v α A B C, ?_⟩
  · exact firstRecoloring_balanced A B p hA hB C
      (fun g => (hItem g).1) (fun j => (hPair j).1)
  · exact secondRecoloring_balanced A B p hA hB C
      (fun g => (hItem g).2) (fun j => (hPair j).2)
  · intro q hq
    exact allPricePairs_colors_opposite A B p C
      (fun j => (hPair j).1) q hq

end FairDivision
