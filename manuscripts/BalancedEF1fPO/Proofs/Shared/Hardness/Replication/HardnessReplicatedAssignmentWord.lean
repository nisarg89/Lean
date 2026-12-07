import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReplicationCounts
import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Bool.AllAny
import Mathlib.Tactic

/-!
# Binary answer words for copied integral allocations

A replicated allocation is one owner index for each of the `A·Q`
item copies. The codec below uses the same self-delimiting natural
words as the valuation instance format. Parsing is total; malformed
words return `none`, while every canonical assignment word decodes
exactly and preserves an arbitrary following suffix during its inner
scan.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Owner indices in the concrete product-index order. -/
def replicatedAssignmentValues {A Q : ℕ}
    (B : ReplicatedAssignment A Q) : List ℕ :=
  List.ofFn (fun z : Fin (A * Q) =>
    (B (finProdFinEquiv.symm z)).val)

/-- Canonical binary word for one copied allocation. -/
def replicatedAssignmentBits {A Q : ℕ}
    (B : ReplicatedAssignment A Q) : List Bool :=
  (replicatedAssignmentValues B).flatMap
    FairDivision.FE.lengthPrefixedNatBits

/-- Decode a fixed number of self-delimiting natural fields, preserving
the unconsumed input. -/
def decodeNatPrefixCount : ℕ → List Bool →
    Option (List ℕ × List Bool)
  | 0, bits => some ([], bits)
  | count + 1, bits => do
      let (head, rest) ←
        FairDivision.FE.decodeLengthPrefixedNatPrefix bits
      let (tail, suffix) ← decodeNatPrefixCount count rest
      pure (head :: tail, suffix)

/-- Exact prefix and suffix law for a list of natural fields. -/
theorem decodeNatPrefixCount_append
    (values : List ℕ) (suffix : List Bool) :
    decodeNatPrefixCount values.length
      (values.flatMap FairDivision.FE.lengthPrefixedNatBits ++ suffix) =
        some (values, suffix) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.length_cons, List.flatMap_cons,
        List.append_assoc]
      simp [decodeNatPrefixCount,
        FairDivision.FE.decodeLengthPrefixedNatPrefix_append,
        ih]

/-- Decode exactly `A·Q` owner fields and reject a nonempty suffix. -/
def decodeReplicatedAssignmentValues
    (A Q : ℕ) (bits : List Bool) : Option (List ℕ) := do
  let (values, suffix) ← decodeNatPrefixCount (A * Q) bits
  if suffix.isEmpty then some values else none

/-- Canonical owner words have exactly the expected number of fields. -/
theorem decodeReplicatedAssignmentValues_roundtrip
    {A Q : ℕ} (B : ReplicatedAssignment A Q) :
    decodeReplicatedAssignmentValues A Q
      (replicatedAssignmentBits B) =
        some (replicatedAssignmentValues B) := by
  have hlength : (replicatedAssignmentValues B).length = A * Q := by
    simp [replicatedAssignmentValues]
  have hParse : decodeNatPrefixCount (A*Q) (replicatedAssignmentBits B)=
      some (replicatedAssignmentValues B,[]) := by
    simpa only [hlength,List.append_nil,replicatedAssignmentBits] using
      decodeNatPrefixCount_append (replicatedAssignmentValues B) []
  unfold decodeReplicatedAssignmentValues
  rw [hParse]
  rfl

/-- Total conversion of a parsed owner list to an allocation. The
modulo is only a fallback for malformed out-of-range owner fields. -/
def assignmentOfValues {A Q : ℕ}
    (hA : 0 < A) (values : List ℕ) :
    ReplicatedAssignment A Q :=
  fun item =>
    let index := (finProdFinEquiv item).val
    ⟨values.getD index 0 % A,
      Nat.mod_lt _ hA⟩

/-- At a canonical word, the modulo fallback is never used. -/
theorem assignmentOfValues_roundtrip
    {A Q : ℕ} (hA : 0 < A)
    (B : ReplicatedAssignment A Q) :
    assignmentOfValues hA (replicatedAssignmentValues B) = B := by
  funext item
  apply Fin.ext
  change (replicatedAssignmentValues B).getD (finProdFinEquiv item).val 0 % A=(B item).val
  have hget : (replicatedAssignmentValues B).getD (finProdFinEquiv item).val 0=(B item).val := by
    rw [List.getD_eq_getElem _ _ (by
      simpa only [replicatedAssignmentValues,List.length_ofFn] using (finProdFinEquiv item).isLt)]
    simp only [replicatedAssignmentValues, List.getElem_ofFn, Fin.eta,
      Equiv.symm_apply_apply]
  rw [hget,Nat.mod_eq_of_lt (B item).isLt]

/-- Total public answer decoder. -/
def decodeReplicatedAssignment?
    (A Q : ℕ) (hA : 0 < A)
    (bits : List Bool) : Option (ReplicatedAssignment A Q) := do
  let values ← decodeReplicatedAssignmentValues A Q bits
  if values.all (fun owner => decide (owner < A)) then
    pure (assignmentOfValues hA values)
  else none

/-- Every canonical copied allocation is recovered exactly. -/
theorem decodeReplicatedAssignment_roundtrip
    {A Q : ℕ} (hA : 0 < A)
    (B : ReplicatedAssignment A Q) :
    decodeReplicatedAssignment? A Q hA
      (replicatedAssignmentBits B) = some B := by
  have hvalid : ∀ owner ∈ replicatedAssignmentValues B,
      owner < A := by
    intro owner howner
    change owner ∈ List.ofFn
      (fun z : Fin (A * Q) =>
        (B (finProdFinEquiv.symm z)).val) at howner
    rw [List.mem_ofFn] at howner
    obtain ⟨z, rfl⟩ := howner
    exact (B (finProdFinEquiv.symm z)).isLt
  have hAll : (replicatedAssignmentValues B).all
      (fun owner => decide (owner < A)) :=
    List.all_iff_forall_prop.mpr hvalid
  unfold decodeReplicatedAssignment?
  rw [decodeReplicatedAssignmentValues_roundtrip]
  change (if (replicatedAssignmentValues B).all (fun owner => decide (owner < A)) = true
    then some (assignmentOfValues hA (replicatedAssignmentValues B)) else none) = some B
  rw [if_pos hAll, assignmentOfValues_roundtrip]


/-- A successfully decoded owner word has exactly the required number
of fields, and every field is a valid agent index. In particular, the
modulo fallback in `assignmentOfValues` cannot create a new accepted
answer. -/
theorem decodeReplicatedAssignment_sound
    {A Q : ℕ} (hA : 0 < A)
    (bits : List Bool) (B : ReplicatedAssignment A Q)
    (hdecode : decodeReplicatedAssignment? A Q hA bits = some B) :
    ∃ values : List ℕ,
      decodeReplicatedAssignmentValues A Q bits = some values ∧
      (∀ owner ∈ values, owner < A) ∧
      B = assignmentOfValues hA values := by
  unfold decodeReplicatedAssignment? at hdecode
  cases hvals : decodeReplicatedAssignmentValues A Q bits with
  | none =>
      simp [hvals] at hdecode
  | some values =>
      rw [hvals] at hdecode
      change (if values.all (fun owner => decide (owner < A)) = true then
        some (assignmentOfValues hA values) else none) = some B at hdecode
      by_cases hvalid : values.all (fun owner => decide (owner < A)) = true
      · have hrange : ∀ owner ∈ values, owner < A :=
          List.all_iff_forall_prop.mp hvalid
        rw [if_pos hvalid] at hdecode
        have hEqual : assignmentOfValues hA values = B := Option.some.inj hdecode
        exact ⟨values, rfl, hrange, hEqual.symm⟩
      · rw [if_neg hvalid] at hdecode
        cases hdecode

end FairDivision.FE.Hardness
