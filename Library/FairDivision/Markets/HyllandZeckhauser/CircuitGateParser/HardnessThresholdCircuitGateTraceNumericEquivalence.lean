import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTraceIndices
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeArithmetic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-!
# Decoded gate trace equals the manuscript's graph-index list

The dynamic numeric trace uses the same finite gate positions as the
pure circuit gadget construction. This lemma connects the arbitrary
source parser's successful array to the graph marker list already
proved correct for the reduction. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateTraceNumericEquivalence

open CircuitGateTraceIndices

/-- Pairing a mapped list with its original indices is a pointwise
map of the same original list. -/
private theorem zip_map_self
    {α β : Type} (xs : List α)
    (f : α → β) :
    (xs.map f).zip xs =
      xs.map (fun x => (f x, x)) := by
  induction xs with
  | nil => simp
  | cons x later ih =>
      simp [ih]

/-- Within the declared table range, the recursive numeric trace is
the flat map over the corresponding finite gate positions. -/
theorem gateTraceIndicesFrom_eq_zip
    (n m : ℕ)
    (gates : List (PureGate n)) :
    ∀ k,
      k + gates.length ≤ m →
      gateTraceIndicesFrom n m k gates =
        (gates.zip
          ((List.finRange m).drop k)).flatMap
            (fun pair =>
              thresholdGateNumericFormula
                pair.2 pair.1) := by
  induction gates with
  | nil =>
      intro k _
      simp [gateTraceIndicesFrom]
  | cons gate later ih =>
      intro k hbound
      have hk : k < m := by
        simp only [List.length_cons] at hbound
        omega
      have htailBound :
          (k + 1) + later.length ≤ m := by
        simp only [List.length_cons] at hbound
        omega
      have hdrop :
          (List.finRange m).drop k =
            (⟨k, hk⟩ : Fin m) ::
              (List.finRange m).drop
                (k + 1) := by
        have hlen :
            k < (List.finRange m).length := by
          simpa using hk
        simpa using
          (List.cons_getElem_drop_succ
            (l := List.finRange m)
            (n := k) (h := hlen)).symm
      rw [gateTraceIndicesFrom,
        hdrop]
      simp only [List.zip_cons_cons,
        List.flatMap_cons]
      rw [ih (k + 1) htailBound]
      simp [hk]

/-- For a complete finite Pure-Circuit, the decoded list trace is
exactly the sparse graph-index list used by the manuscript reduction.
-/
theorem gateTraceIndices_ofFn_eq_circuit
    {n m : ℕ} (C : PureCircuit n m) :
    gateTraceIndices n m
      (List.ofFn C.gate) =
        thresholdCircuitEdgeIndexList C := by
  have hlen :
      (List.ofFn C.gate).length = m := by
    simp
  have hbound :
      0 + (List.ofFn C.gate).length ≤ m := by
    simp [hlen]
  rw [gateTraceIndices,
    gateTraceIndicesFrom_eq_zip
      n m (List.ofFn C.gate)
      0 hbound]
  simp only [List.drop_zero]
  rw [List.ofFn_eq_map,
    zip_map_self]
  simp only [List.flatMap_map]
  rw [thresholdCircuitEdgeIndexList_eq_numeric]

end CircuitGateTraceNumericEquivalence
end FairDivision.FE.Hardness
