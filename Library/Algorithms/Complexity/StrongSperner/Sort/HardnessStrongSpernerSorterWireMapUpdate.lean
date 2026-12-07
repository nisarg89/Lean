import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterScheduleWords
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorNetworkGates
import Mathlib.Tactic

/-!
# Two-cell numeric wire-map update for one comparator

The manuscript's comparator construction changes only its low and
high wire references.  The physical implementation performs exactly
two stores into the current wire-map array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterWireMapUpdate

open StrongSpernerSorterScheduleWords

/-- Array state after the low and high comparator outputs replace the
two old wire references. -/
def updatedWireWords
    {K wires : ℕ}
    (g : ComparatorStep K)
    (before : Fin K → Fin wires)
    (out : Fin 5 → Fin wires) : List ℕ :=
  ((wireWords before).set g.low.val (out 2).val).set
    g.high.val (out 4).val

theorem updatedWireWords_length
    {K wires : ℕ}
    (g : ComparatorStep K)
    (before : Fin K → Fin wires)
    (out : Fin 5 → Fin wires) :
    (updatedWireWords g before out).length = K := by
  simp [updatedWireWords, wireWords_length]

/-- The physical pair of stores gives the exact symbolic state used
by `comparatorNetworkConstruction`. -/
theorem updatedWireWords_eq
    {K wires : ℕ}
    (g : ComparatorStep K)
    (before : Fin K → Fin wires)
    (out : Fin 5 → Fin wires) :
    updatedWireWords g before out =
      wireWords (comparatorWireUpdate g before out) := by
  apply List.ext_getElem
  · simp [updatedWireWords, wireWords_length]
  · intro j hj hk
    let i : Fin K := ⟨j, by simpa [updatedWireWords_length] using hj⟩
    by_cases hlow : i = g.low
    · have hval : j = g.low.val := by
        simpa [i] using congrArg Fin.val hlow
      have hne : g.low.val ≠ g.high.val := by
        intro heq
        exact g.distinct (Fin.ext heq)
      simp [updatedWireWords, wireWords,
        comparatorWireUpdate, i, hlow,
        hval, hne, Ne.symm hne, List.getElem_set]
    · by_cases hhigh : i = g.high
      · have hval : j = g.high.val := by
          simpa [i] using congrArg Fin.val hhigh
        have hne : g.high.val ≠ g.low.val := by
          intro heq
          exact g.distinct ((Fin.ext heq).symm)
        have hhighLow : g.high ≠ g.low := by
          intro heq
          exact g.distinct heq.symm
        simp [updatedWireWords, wireWords,
          comparatorWireUpdate, i, hlow,
          hhigh, hval, hne, hhighLow,
          List.getElem_set]
      · have hlowVal : j ≠ g.low.val := by
          intro heq
          exact hlow (Fin.ext heq)
        have hhighVal : j ≠ g.high.val := by
          intro heq
          exact hhigh (Fin.ext heq)
        simp [updatedWireWords, wireWords,
          comparatorWireUpdate, i, hlow,
          hhigh, hlowVal, hhighVal,
          Ne.symm hlowVal, Ne.symm hhighVal,
          List.getElem_set]

end StrongSpernerSorterWireMapUpdate
end FairDivision.FE.Hardness
