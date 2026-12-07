import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnListOriginShift
import Complexitylib.Classes.Containments.Internal.FPBridge

/-!
# Polynomial-time first-bit conjugation for the external EOL origin

FE's mathematical source-bit flip is a concrete FP function. The pinned
ComplexityLib Cobham closure package supplies the list-tail, constant,
append, and leading-bit selection machines. This removes the source-origin
translation itself from the remaining uniform FP obligations; the FE
successor, predecessor, label oracle, and width ruler still need FP proofs.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Complexity

/-- FE's exact first-bit involution is a uniform polynomial-time Boolean-list
function, including its empty-list branch. -/
theorem kuhnFlipSourceBit_mem_FP : kuhnFlipSourceBit ∈ FP := by
  have hid : (fun x : List Bool => x) ∈ FP :=
    CobhamFP_subset_FP (Cobham.proj 0)
  have htail : (fun x : List Bool => x.tail) ∈ FP :=
    CobhamFP_subset_FP Cobham.tail
  have hfalse : (fun _ : List Bool => [false]) ∈ FP :=
    constFn_mem_FP [false]
  have htrue : (fun _ : List Bool => [true]) ∈ FP :=
    constFn_mem_FP [true]
  have hzero : (fun x : List Bool => [false] ++ x.tail) ∈ FP :=
    Cobham.appendFn_mem_FP hfalse htail
  have hone : (fun x : List Bool => [true] ++ x.tail) ∈ FP :=
    Cobham.appendFn_mem_FP htrue htail
  have hselect :
      (fun x : List Bool =>
        Cobham.selectHead x ([false] ++ x.tail) ([true] ++ x.tail)) ∈ FP :=
    Cobham.selectHeadFn_mem_FP hid hzero hone
  apply mem_FP_of_eq hselect
  intro x
  cases x with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Conjugating any already polynomial-time Boolean-list pointer by FE's
source-bit flip remains polynomial-time. -/
theorem kuhnConjugateSourceBit_mem_FP
    (f : List Bool → List Bool) (hf : f ∈ FP) :
    kuhnConjugateSourceBit f ∈ FP := by
  have hinner := mem_FP_comp kuhnFlipSourceBit_mem_FP hf
  have houter := mem_FP_comp hinner kuhnFlipSourceBit_mem_FP
  exact mem_FP_of_eq houter (fun _ => rfl)

end FairDivision.FE
