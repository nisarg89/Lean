import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTableSemanticBounds
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# List view of the public finite gate-table parser

The physical loop accumulates one decoded gate at a time. This list
view is definitionally recursive on the remaining record count and is
proved equivalent to the public `Fin m` table decoder. Source staged
without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateListParser

open CircuitGateTableSemanticBounds

/-- Parse exactly `m` records as an ordered gate list. -/
def decodePureGateList (n : ℕ) :
    ℕ → List Bool →
      Option (List (PureGate n) × List Bool)
  | 0, bits => some ([], bits)
  | m + 1, bits => do
      let (gate, rest) ←
        decodePureGatePrefix n bits
      let (gates, tail) ←
        decodePureGateList n m rest
      pure (gate :: gates, tail)

/-- The list parser is exactly the public finite-table parser with its
`Fin m` function converted to an ordered list. -/
theorem decodePureGateList_eq_table
    (n m : ℕ) (bits : List Bool) :
    decodePureGateList n m bits =
      (decodePureGateTable n m bits).map
        (fun result =>
          (List.ofFn result.1,
            result.2)) := by
  induction m generalizing bits with
  | zero =>
      simp [decodePureGateList, decodePureGateTable]
  | succ m ih =>
      cases hg : decodePureGatePrefix n bits with
      | none =>
          simp [decodePureGateList, decodePureGateTable, hg]
      | some gr =>
          rcases gr with ⟨gate, rest⟩
          cases ht : decodePureGateTable n m rest with
          | none =>
              simp [decodePureGateList, decodePureGateTable, hg, ih, ht]
          | some tr =>
              rcases tr with ⟨table, tail⟩
              simp [decodePureGateList, decodePureGateTable, hg, ih, ht,
                List.ofFn_cons]

/-- A successful list parse contains exactly the declared number of
gates. -/
theorem decodePureGateList_length
    (n m : ℕ) (bits : List Bool)
    (gates : List (PureGate n))
    (tail : List Bool)
    (h : decodePureGateList n m bits =
      some (gates, tail)) :
    gates.length = m := by
  induction m generalizing bits gates tail with
  | zero =>
      have heq : (([], bits) : List (PureGate n) × List Bool) =
          (gates, tail) := Option.some.inj h
      simpa using congrArg
        (fun result : List (PureGate n) × List Bool => result.1.length)
        heq.symm
  | succ m ih =>
      cases hg : decodePureGatePrefix n bits with
      | none =>
          simp [decodePureGateList, hg] at h
      | some gr =>
          rcases gr with ⟨gate, rest⟩
          cases ht : decodePureGateList n m rest with
          | none =>
              simp [decodePureGateList,
                hg, ht] at h
          | some tr =>
              rcases tr with ⟨later, remaining⟩
              have heq :
                  (gate :: later, remaining) =
                    (gates, tail) := by
                exact Option.some.inj
                  (by simpa [decodePureGateList,
                    hg, ht] using h)
              have hgates : gates = gate :: later :=
                (congrArg Prod.fst heq).symm
              rw [hgates, List.length_cons, ih rest later remaining ht]

/-- The residual Boolean suffix of a successful list parse is
strictly bounded by its record count. -/
theorem decodePureGateList_suffix_bound
    (n m : ℕ) (bits : List Bool)
    (gates : List (PureGate n))
    (tail : List Bool)
    (h : decodePureGateList n m bits =
      some (gates, tail)) :
    tail.length + m ≤ bits.length := by
  induction m generalizing bits gates tail with
  | zero =>
      have heq : (([], bits) : List (PureGate n) × List Bool) =
          (gates, tail) := Option.some.inj h
      have htail : bits = tail := congrArg Prod.snd heq
      simp [htail]
  | succ m ih =>
      cases hg : decodePureGatePrefix n bits with
      | none =>
          simp [decodePureGateList, hg] at h
      | some gr =>
          rcases gr with ⟨gate, rest⟩
          cases ht : decodePureGateList n m rest with
          | none =>
              simp [decodePureGateList,
                hg, ht] at h
          | some tr =>
              rcases tr with ⟨later, remaining⟩
              have heq :
                  (gate :: later, remaining) =
                    (gates, tail) := by
                exact Option.some.inj
                  (by simpa [decodePureGateList,
                    hg, ht] using h)
              have hremaining : remaining = tail := congrArg Prod.snd heq
              have hhead :=
                gateRecord_suffix_lt
                  n bits gate rest hg
              have htail :=
                ih rest later remaining ht
              rw [← hremaining]
              omega

/-- Parsing two consecutive blocks is the same as parsing their
combined declared record count. -/
theorem decodePureGateList_add
    (n k l : ℕ) (bits : List Bool) :
    decodePureGateList n (k + l) bits = (do
      let (first, rest) ←
        decodePureGateList n k bits
      let (second, tail) ←
        decodePureGateList n l rest
      pure (first ++ second, tail)) := by
  induction k generalizing bits with
  | zero =>
      simp [decodePureGateList]
  | succ k ih =>
      cases hg : decodePureGatePrefix n bits with
      | none =>
          simp [decodePureGateList, Nat.succ_add, hg]
      | some gr =>
          rcases gr with ⟨gate, rest⟩
          cases hp : decodePureGateList n k rest with
          | none =>
              simp [decodePureGateList, Nat.succ_add, hg, ih, hp]
          | some pr =>
              rcases pr with ⟨first, middle⟩
              cases hs : decodePureGateList n l middle with
              | none =>
                  simp [decodePureGateList, Nat.succ_add, hg, ih, hp, hs]
              | some sr =>
                  rcases sr with ⟨second, tail⟩
                  simp [decodePureGateList, Nat.succ_add, hg, ih, hp, hs,
                    List.cons_append]

/-- One more gate record extends the decoded prefix by precisely its
single public gate. -/
theorem decodePureGateList_succ_from_prefix
    (n k : ℕ) (bits rest tail : List Bool)
    («prefix» : List (PureGate n))
    (gate : PureGate n)
    (hprefix : decodePureGateList n k bits =
      some («prefix», rest))
    (hgate : decodePureGatePrefix n rest =
      some (gate, tail)) :
    decodePureGateList n (k + 1) bits =
      some («prefix» ++ [gate], tail) := by
  rw [decodePureGateList_add]
  simp [hprefix, decodePureGateList,
    hgate]

/-- A complete public table parse is the list parse followed by the
finite table's canonical enumeration. -/
theorem decodePureGateList_of_table
    (n m : ℕ) (bits : List Bool)
    (table : Fin m → PureGate n)
    (tail : List Bool)
    (h : decodePureGateTable n m bits =
      some (table, tail)) :
    decodePureGateList n m bits =
      some (List.ofFn table, tail) := by
  rw [decodePureGateList_eq_table,
    h]
  rfl

end CircuitGateListParser
end FairDivision.FE.Hardness
