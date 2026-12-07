import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateParserSemanticBounds
import Mathlib.Tactic

/-!
# Strict consumption by the public finite gate-table parser

Each successful gate record consumes its two-bit tag and at least one
framed wire field. A table of `m` decoded records therefore consumes
at least `m` Boolean symbols. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateTableSemanticBounds

open CircuitGateParserSemanticBounds

/-- Every successfully decoded gate record leaves a strictly shorter
Boolean suffix. -/
theorem gateRecord_suffix_lt
    (n : ℕ) (bits : List Bool)
    (gate : PureGate n)
    (tail : List Bool)
    (h : decodePureGatePrefix n bits =
      some (gate, tail)) :
    tail.length < bits.length := by
  cases bits with
  | nil =>
      simp [decodePureGatePrefix] at h
  | cons a rest =>
      cases rest with
      | nil =>
          simp [decodePureGatePrefix] at h
      | cons b body =>
          cases a with
          | false =>
              cases b with
              | false =>
                  cases hu :
                      decodePureWireIndexPrefix n body with
                  | none =>
                      simp [decodePureGatePrefix,
                        hu] at h
                  | some ur =>
                      rcases ur with ⟨u, restU⟩
                      cases hv :
                          decodePureWireIndexPrefix
                            n restU with
                      | none =>
                          simp [decodePureGatePrefix,
                            hu, hv] at h
                      | some vr =>
                          rcases vr with ⟨v, restV⟩
                          have heq :
                              (.neg u v, restV) =
                                (gate, tail) := by
                            exact Option.some.inj
                              (by simpa
                                [decodePureGatePrefix,
                                  hu, hv] using h)
                          cases heq
                          have hfirst :=
                            wireIndex_suffix_lt
                              n body u restU hu
                          have hsecond :=
                            wireIndex_suffix_lt
                              n restU v tail hv
                          simp only [List.length_cons]
                          omega
              | true =>
                  cases hu :
                      decodePureWireIndexPrefix n body with
                  | none =>
                      simp [decodePureGatePrefix,
                        hu] at h
                  | some ur =>
                      rcases ur with ⟨u, restU⟩
                      cases hv :
                          decodePureWireIndexPrefix
                            n restU with
                      | none =>
                          simp [decodePureGatePrefix,
                            hu, hv] at h
                      | some vr =>
                          rcases vr with ⟨v, restV⟩
                          cases hw :
                              decodePureWireIndexPrefix
                                n restV with
                          | none =>
                              simp [decodePureGatePrefix,
                                hu, hv, hw] at h
                          | some wr =>
                              rcases wr with ⟨w, restW⟩
                              have heq :
                                  (.nor u v w, restW) =
                                    (gate, tail) := by
                                exact Option.some.inj
                                  (by simpa
                                    [decodePureGatePrefix,
                                      hu, hv, hw]
                                    using h)
                              cases heq
                              have hfirst :=
                                wireIndex_suffix_lt
                                  n body u restU hu
                              have hsecond :=
                                wireIndex_suffix_lt
                                  n restU v restV hv
                              have hthird :=
                                wireIndex_suffix_lt
                                  n restV w tail hw
                              simp only [List.length_cons]
                              omega
          | true =>
              cases b with
              | false =>
                  cases hu :
                      decodePureWireIndexPrefix n body with
                  | none =>
                      simp [decodePureGatePrefix,
                        hu] at h
                  | some ur =>
                      rcases ur with ⟨u, restU⟩
                      cases hv :
                          decodePureWireIndexPrefix
                            n restU with
                      | none =>
                          simp [decodePureGatePrefix,
                            hu, hv] at h
                      | some vr =>
                          rcases vr with ⟨v, restV⟩
                          cases hw :
                              decodePureWireIndexPrefix
                                n restV with
                          | none =>
                              simp [decodePureGatePrefix,
                                hu, hv, hw] at h
                          | some wr =>
                              rcases wr with ⟨w, restW⟩
                              have heq :
                                  (.purify u v w,
                                    restW) =
                                    (gate, tail) := by
                                exact Option.some.inj
                                  (by simpa
                                    [decodePureGatePrefix,
                                      hu, hv, hw]
                                    using h)
                              cases heq
                              have hfirst :=
                                wireIndex_suffix_lt
                                  n body u restU hu
                              have hsecond :=
                                wireIndex_suffix_lt
                                  n restU v restV hv
                              have hthird :=
                                wireIndex_suffix_lt
                                  n restV w tail hw
                              simp only [List.length_cons]
                              omega
              | true =>
                  simp [decodePureGatePrefix] at h

/-- A successful parse of `m` records consumes at least `m` input
symbols and never grows the residual Boolean suffix. -/
theorem gateTable_suffix_bound
    (n m : ℕ) (bits : List Bool)
    (table : Fin m → PureGate n)
    (tail : List Bool)
    (h : decodePureGateTable n m bits =
      some (table, tail)) :
    tail.length + m ≤ bits.length := by
  induction m generalizing bits tail with
  | zero =>
      have htable : table = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst table
      simp [decodePureGateTable] at h
      cases h
      simp
  | succ m ih =>
      cases hh : decodePureGatePrefix n bits with
      | none =>
          simp [decodePureGateTable, hh] at h
      | some headResult =>
          rcases headResult with ⟨head, rest⟩
          cases ht : decodePureGateTable
              n m rest with
          | none =>
              simp [decodePureGateTable,
                hh, ht] at h
          | some tailResult =>
              rcases tailResult with
                ⟨restTable, remaining⟩
              have heq :
                  (Fin.cons head restTable,
                    remaining) =
                      (table, tail) := by
                exact Option.some.inj
                  (by simpa
                    [decodePureGateTable,
                      hh, ht] using h)
              have hremaining : remaining = tail :=
                congrArg Prod.snd heq
              have hhead :=
                gateRecord_suffix_lt
                  n bits head rest hh
              have htail :=
                ih (bits := rest) (table := restTable)
                  (tail := remaining) ht
              rw [hremaining] at htail
              omega

end CircuitGateTableSemanticBounds
end FairDivision.FE.Hardness
