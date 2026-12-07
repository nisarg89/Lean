import FairDivision.Definitions
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBitExtrema
import OAI.Computability.QuantumFactoring.BitStackDivision

/-! Bounded binary-to-unary conversion for assignment-table dimensions. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedUnaryDivision
open OAI.ExactQuantumFactoring.BitStackProgram Procedure

abbrev pairCode := prodCode unaryCode unaryCode
abbrev boundedCode := prodCode unaryCode Nat.bits

private theorem threshold_index (b z : ℕ) :
    BivaluedBitExtrema.firstIndex ((List.range b).map (fun j => decide (z ≤ j))) = min b z := by
  rw [BivaluedBitExtrema.firstIndex,List.findIdx_map]
  by_cases h : z < b
  · rw [min_eq_right h.le]
    apply (List.findIdx_eq (by simpa using h)).2
    exact ⟨by simp,fun j hj => by simp [Nat.not_le_of_lt hj]⟩
  · rw [min_eq_left (Nat.le_of_not_gt h)]
    have no := (List.findIdx_eq_length (p:=id ∘ fun j : ℕ => decide (z ≤ j))
      (xs:=List.range b)).mpr (by
        intro j hj
        have jb := List.mem_range.mp hj
        simp [Nat.not_le_of_lt (by omega : j < z)])
    simpa using no

noncomputable def boundedProgram : Procedure boundedCode unaryCode
    (fun z => min z.1 z.2) := by
  let lim := first unaryCode Nat.bits
  let testCode := prodCode unaryCode boundedCode
  let idx := unaryToBits.comp (first unaryCode boundedCode)
  let val := (second unaryCode Nat.bits).comp (second unaryCode boundedCode)
  let test := binaryLe.comp (val.pair idx)
  let flags := (tabulate false (f:=fun z j => decide (z.2 ≤ j)) test).comp (lim.pair (identity boundedCode))
  exact (BivaluedBitExtrema.indexProgram.comp flags).congrFun (fun z => threshold_index z.1 z.2)

noncomputable def quotient : Procedure pairCode unaryCode (fun z => z.1/z.2) := by
  let a := first unaryCode unaryCode
  let b := second unaryCode unaryCode
  let val := binaryDiv.comp ((unaryToBits.comp a).pair (unaryToBits.comp b))
  exact (boundedProgram.comp (a.pair val)).congrFun (fun z => min_eq_right (Nat.div_le_self z.1 z.2))

noncomputable def remainder : Procedure pairCode unaryCode (fun z => z.1%z.2) := by
  let a := first unaryCode unaryCode
  let b := second unaryCode unaryCode
  let val := binaryMod.comp ((unaryToBits.comp a).pair (unaryToBits.comp b))
  exact (boundedProgram.comp (a.pair val)).congrFun (fun z => min_eq_right (Nat.mod_le z.1 z.2))

noncomputable def upper : Procedure pairCode unaryCode (fun z => upperSize z.1 z.2) := by
  let qr := swap unaryCode unaryCode
  let q := quotient.comp qr
  let r := remainder.comp qr
  let zero := constant pairCode unaryCode 0
  let exactDiv := unaryLe.comp (r.pair zero)
  exact ((choose (unarySuccessor.comp q) q).comp (exactDiv.pair (identity pairCode))).congrFun (by
    intro z
    change (if decide (z.2%z.1 ≤ 0) then z.2/z.1 else z.2/z.1+1) = upperSize z.1 z.2
    by_cases h : z.2%z.1=0 <;> simp [upperSize,h])

end FairDivision.FE.MixedManna.Interval.BivaluedUnaryDivision
