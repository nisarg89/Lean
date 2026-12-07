import FairDivision.Computation.Optimization.Convexity.RecoloringScoreEquality
import FairDivision.Computation.Optimization.Prefixes.DisjointPrefixShift

/-!
# Positive-price interlacing of two score maximizers

Score optimality makes the recoloring envelope exact. Shifted choices
from the two disjoint original copy sides then give the cross-agent
prefix-increment inequalities.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Equality at one recolored prefix forces the original positive-price
prefix increments to interlace. -/
theorem positivePrefix_interlace_of_recolor_eq {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (i : Fin n)
    (hPosPairs : ∀ q ∈
      (consecutivePairing (positiveCopyList A B p i)).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ)
    (hEq : pairedPrefix p A B i (k + 1) =
      pairedPrefix p (firstRecoloring A B C)
        (secondRecoloring A B C) i (k + 1)) :
    prefixBest p (bundle A i) (k + 2) -
        prefixBest p (bundle A i) (k + 1) ≤
      prefixBest p (bundle B i) (k + 1) -
        prefixBest p (bundle B i) k ∧
    prefixBest p (bundle B i) (k + 2) -
        prefixBest p (bundle B i) (k + 1) ≤
      prefixBest p (bundle A i) (k + 1) -
        prefixBest p (bundle A i) k := by
  classical
  dsimp [pairedPrefix] at hEq
  have hEnv := positivePrefix_envelope A B p C hItem i hPosPairs (k + 1)
  have hCombined : finitePrefixBest (itemCopyPrice p)
      (positiveItemCopies A B p i) (2 * (k + 1)) =
      prefixBest p (bundle A i) (k + 1) +
        prefixBest p (bundle B i) (k + 1) := by
    linarith [hEnv.1, hEnv.2]
  have hUnion : finitePrefixBest (itemCopyPrice p)
      (positiveSideCopies A p i false ∪
        positiveSideCopies B p i true) (2 * (k + 1)) =
      finitePrefixBest (itemCopyPrice p)
        (positiveSideCopies A p i false) (k + 1) +
      finitePrefixBest (itemCopyPrice p)
        (positiveSideCopies B p i true) (k + 1) := by
    calc
      _ = finitePrefixBest (itemCopyPrice p)
          (positiveItemCopies A B p i) (2 * (k + 1)) := by
        rw [positiveItemCopies_eq_sides]
      _ = prefixBest p (bundle A i) (k + 1) +
          prefixBest p (bundle B i) (k + 1) := hCombined
      _ = _ := by
        rw [prefixBest_eq_positiveSideCopies A p i false (k + 1),
          prefixBest_eq_positiveSideCopies B p i true (k + 1)]
  have hInt := prefix_increment_interlace_of_disjoint_union_eq
    (itemCopyPrice p)
    (positiveSideCopies A p i false)
    (positiveSideCopies B p i true)
    (positiveSideCopies_disjoint A B p i) k hUnion
  simpa only [← prefixBest_eq_positiveSideCopies A p i false (k + 2),
    ← prefixBest_eq_positiveSideCopies A p i false (k + 1),
    ← prefixBest_eq_positiveSideCopies A p i false k,
    ← prefixBest_eq_positiveSideCopies B p i true (k + 2),
    ← prefixBest_eq_positiveSideCopies B p i true (k + 1),
    ← prefixBest_eq_positiveSideCopies B p i true k] using hInt

end FairDivision.Optimization
