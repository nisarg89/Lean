import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGatePrefix
import Mathlib.Tactic

/-!
# Exact materialization of a sparse numeric index array

Writing a list of values from cursor zero into an equal-length zeroed
array leaves exactly that list. This permits the generic gate-loop
output to feed the fixed sparse graph marker without padding or an
unverified array conversion.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateIndexArrayFinish

open CircuitGateScheduleRAM

/-- Filling cells at or above cursor `i` preserves every earlier cell. -/
theorem fillIndexSuffix_before
    (arr : List ℕ) (i : ℕ) (values : List ℕ)
    (j : ℕ) (hj : j < i) (hjArr : j < arr.length) :
    (fillIndexSuffix arr i values)[j]'(by
      rw [fillIndexSuffix_length]
      exact hjArr) = arr[j] := by
  induction values generalizing arr i with
  | nil =>
      simp [fillIndexSuffix]
  | cons p rest ih =>
      have hjSet : j < (arr.set i p).length := by
        simpa using hjArr
      have hjNext : j < i + 1 := by omega
      simpa only [fillIndexSuffix] using
        (ih (arr.set i p) (i + 1) hjNext hjSet).trans
          (List.getElem_set_of_ne (by omega : i ≠ j)
            p hjSet)

/-- Every newly written cell contains its corresponding list entry. -/
theorem fillIndexSuffix_inside
    (arr : List ℕ) (i : ℕ) (values : List ℕ)
    (hcap : i + values.length ≤ arr.length)
    (r : ℕ) (hr : r < values.length) :
    (fillIndexSuffix arr i values)[i + r]'(by
      rw [fillIndexSuffix_length]
      omega) = values[r] := by
  induction values generalizing arr i r with
  | nil =>
      simp at hr
  | cons p rest ih =>
      cases r with
      | zero =>
          have hiArr : i < arr.length := by omega
          have hiSet : i < (arr.set i p).length := by
            simpa using hiArr
          have hbefore := fillIndexSuffix_before
            (arr.set i p) (i + 1) rest i
            (by omega) hiSet
          simpa [fillIndexSuffix] using
            hbefore.trans (by simp [List.getElem_set,
              hiArr])
      | succ r =>
          have hcapRest :
              (i + 1) + rest.length ≤
                (arr.set i p).length := by
            simp only [List.length_set, List.length_cons] at hcap ⊢
            omega
          have hrRest : r < rest.length := by
            simpa using hr
          have htail := ih (arr.set i p)
            (i + 1) hcapRest r hrRest
          have hIndex : i + 1 + r = i + (r + 1) := by omega
          simpa [fillIndexSuffix, hIndex] using htail

/-- A zeroed array with exactly the output length becomes the output
list after the physical consecutive writes. -/
theorem fillIndexSuffix_replicate_eq
    (values : List ℕ) :
    fillIndexSuffix
      (List.replicate values.length 0) 0 values =
        values := by
  apply List.ext_getElem
  · simpa [fillIndexSuffix_length]
  intro k hk₁ hk₂
  have hcap :
      0 + values.length ≤
        (List.replicate values.length 0).length := by
    simp
  simpa using fillIndexSuffix_inside
    (List.replicate values.length 0) 0 values
    hcap k (by simpa using hk₂)

end CircuitGateIndexArrayFinish
end FairDivision.FE.Hardness
