import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterScheduleWords
import Mathlib.Tactic

/-!
# Numeric recurrence for the fixed bitonic comparator schedule

The paper's sorter uses the checked AKS bitonic network.  This file
exposes its comparator list as an elementary recursive list of pairs
of natural-number wire addresses.  The recurrence is the specification
for a physical schedule generator; no comparator list is placed in the
initial machine state.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicNumericSchedule

open StrongSpernerSorterScheduleWords

/-- Erase comparator proofs, retaining the ordered numeric endpoints. -/
def pairWords {n : ℕ} (cs : List (Comparator n)) :
    List (ℕ × ℕ) :=
  cs.map fun c => (c.i.val, c.j.val)

def shiftPairs (offset : ℕ) (ps : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  ps.map fun p => (offset + p.1, offset + p.2)

def comparePairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.finRange (2 ^ k)).map fun i =>
    (i.val, i.val + 2 ^ k)

def crossPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.finRange (2 ^ k)).map fun i =>
    (i.val, 2 ^ (k + 1) - 1 - i.val)

/-- The exact recursive comparator order of the power-of-two merge. -/
def mergePairs : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
      comparePairs k ++
        shiftPairs 0 (mergePairs k) ++
        shiftPairs (2 ^ k) (mergePairs k)

/-- The exact recursive comparator order of the power-of-two sort. -/
def sortPairs : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
      shiftPairs 0 (sortPairs k) ++
        shiftPairs (2 ^ k) (sortPairs k) ++
        crossPairs k ++
        shiftPairs 0 (mergePairs k) ++
        shiftPairs (2 ^ k) (mergePairs k)

theorem pairWords_shiftEmbed {m : ℕ}
    (net : ComparatorNetwork m) (n offset : ℕ)
    (h : offset + m ≤ n) :
    pairWords (net.shiftEmbed n offset h).comparators =
      shiftPairs offset (pairWords net.comparators) := by
  simp [pairWords, shiftPairs,
    ComparatorNetwork.shiftEmbed, List.map_map]

theorem pairWords_compareLayer (k : ℕ) :
    pairWords (bitonicCompareLayer k).comparators =
      comparePairs k := by
  simp [pairWords, comparePairs,
    bitonicCompareLayer, List.map_map]

theorem pairWords_crossLayer (k : ℕ) :
    pairWords (bitonicCrossLayer k).comparators =
      crossPairs k := by
  simp [pairWords, crossPairs,
    bitonicCrossLayer, List.map_map]

theorem pairWords_append {n : ℕ}
    (xs ys : List (Comparator n)) :
    pairWords (xs ++ ys) =
      pairWords xs ++ pairWords ys := by
  simp [pairWords]

theorem pairWords_bitonicMerge (k : ℕ) :
    pairWords (bitonicMerge k).comparators =
      mergePairs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [bitonicMerge, mergePairs,
        pairWords_append, pairWords_shiftEmbed,
        pairWords_compareLayer, ih]

theorem pairWords_bitonicSort (k : ℕ) :
    pairWords (bitonicSort k).comparators =
      sortPairs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [bitonicSort, sortPairs,
        pairWords_append, pairWords_shiftEmbed,
        pairWords_crossLayer,
        pairWords_bitonicMerge, ih]

/-- Restriction removes precisely the pairs with an endpoint outside
the target wire range, without changing the order of retained pairs. -/
theorem pairWords_restrictFilter {n : ℕ}
    (cs : List (Comparator n)) (K : ℕ) :
    pairWords (cs.filterMap (restrictFilter K)) =
      (pairWords cs).filter
        (fun p => decide (p.1 < K ∧ p.2 < K)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases hi : c.i.val < K
      · by_cases hj : c.j.val < K
        · simpa [pairWords, restrictFilter,
            hi, hj] using ih
        · simpa [pairWords, restrictFilter,
            hi, hj] using ih
      · simpa [pairWords, restrictFilter,
          hi] using ih

/-- Numeric comparator schedule on exactly `K` wires. -/
def restrictedSortPairs (K : ℕ) : List (ℕ × ℕ) :=
  (sortPairs (Nat.clog 2 K)).filter
    (fun p => decide (p.1 < K ∧ p.2 < K))

theorem pairWords_bitonicNetwork (K : ℕ) :
    pairWords (bitonicNetwork K).comparators =
      restrictedSortPairs K := by
  simp [bitonicNetwork, ComparatorNetwork.restrictWires,
    restrictedSortPairs, pairWords_restrictFilter,
    pairWords_bitonicSort]

theorem lowWords_eq_pairs (K : ℕ) :
    lowWords K = (restrictedSortPairs K).map Prod.fst := by
  calc
    lowWords K =
        (paperBitonicSteps K).map
          (fun c => c.low.val) := by
            simpa only [lowWords, stepAt, paperSorterSteps,
              List.get_eq_getElem] using
                (List.ofFn_getElem_eq_map (paperBitonicSteps K)
                  (fun c : ComparatorStep K => c.low.val))
    _ = (pairWords (bitonicNetwork K).comparators).map
          Prod.fst := by
            simp [paperBitonicSteps, aksComparatorStep,
              pairWords, List.map_map]
    _ = (restrictedSortPairs K).map Prod.fst := by
          rw [pairWords_bitonicNetwork]

theorem highWords_eq_pairs (K : ℕ) :
    highWords K = (restrictedSortPairs K).map Prod.snd := by
  calc
    highWords K =
        (paperBitonicSteps K).map
          (fun c => c.high.val) := by
            simpa only [highWords, stepAt, paperSorterSteps,
              List.get_eq_getElem] using
                (List.ofFn_getElem_eq_map (paperBitonicSteps K)
                  (fun c : ComparatorStep K => c.high.val))
    _ = (pairWords (bitonicNetwork K).comparators).map
          Prod.snd := by
            simp [paperBitonicSteps, aksComparatorStep,
              pairWords, List.map_map]
    _ = (restrictedSortPairs K).map Prod.snd := by
          rw [pairWords_bitonicNetwork]

theorem restrictedSortPairs_length_le_cube (K : ℕ) :
    (restrictedSortPairs K).length ≤ K ^ 3 := by
  have h := (schedule_length_le_cube K).1
  rw [lowWords_eq_pairs, List.length_map] at h
  exact h

end StrongSpernerBitonicNumericSchedule
end FairDivision.FE.Hardness
