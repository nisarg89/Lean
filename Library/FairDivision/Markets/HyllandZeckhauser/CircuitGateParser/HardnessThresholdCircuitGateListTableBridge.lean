import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateListParser
import Mathlib.Tactic

/-!
# Successful gate-list parses determine a finite public table

The physical parser accumulates a list. The source codec returns a
`Fin m` indexed table. These results identify the two successful
outcomes, including their unconsumed suffixes. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateListTableBridge

open CircuitGateListParser

/-- A successful physical list parse is a successful parse by the
public finite-table codec, with the same ordered gates and suffix. -/
theorem decodePureGateList_to_table
    (n m : ℕ) (bits : List Bool)
    (gates : List (PureGate n))
    (tail : List Bool)
    (h : decodePureGateList n m bits =
      some (gates, tail)) :
    ∃ table : Fin m → PureGate n,
      decodePureGateTable n m bits =
        some (table, tail) ∧
      gates = List.ofFn table := by
  rw [decodePureGateList_eq_table] at h
  cases ht : decodePureGateTable n m bits with
  | none =>
      simp [ht] at h
  | some tr =>
      rcases tr with ⟨table, rest⟩
      have heq :
          (List.ofFn table, rest) =
            (gates, tail) := by
        exact Option.some.inj
          (by simpa [ht] using h)
      have hgate : gates = List.ofFn table :=
        (congrArg Prod.fst heq).symm
      have htail : rest = tail := congrArg Prod.snd heq
      exact ⟨table, by simpa [ht, htail], hgate⟩

/-- If the physical parser consumed the entire record word, its
successful finite table is a complete standalone gate table. -/
theorem decodePureGateList_to_complete_table
    (n m : ℕ) (bits : List Bool)
    (gates : List (PureGate n))
    (h : decodePureGateList n m bits =
      some (gates, [])) :
    ∃ table : Fin m → PureGate n,
      decodePureGateTable n m bits =
        some (table, []) ∧
      gates = List.ofFn table :=
  decodePureGateList_to_table
    n m bits gates [] h

end CircuitGateListTableBridge
end FairDivision.FE.Hardness
