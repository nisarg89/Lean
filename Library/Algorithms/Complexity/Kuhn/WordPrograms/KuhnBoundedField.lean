import Algorithms.Complexity.Kuhn.WordPrograms.KuhnCoordinateField
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP

/-! Decode a small padded field against an explicit unary dimension budget. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnBoundedField
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
abbrev W := List Bool
def read (bound : W→ℕ) (raw : W→W) (z : W) := (List.range (bound z+1)).findIdx
  (fun i=> decide (KuhnCoordinateField.minimal (raw z)=i.bits))
theorem read_unary {bound : W→ℕ} {raw : W→W} (hb : UnaryFn bound) (hr : raw∈FP) : UnaryFn (read bound raw) := by
  have normal:=mem_FP_comp hr KuhnCoordinateField.minimal_fp
  have cmp:=FPWordPredicates.wordEq (mem_FP_comp Cobham.fstBlock_mem_FP normal) (bits_mem_FP UnaryFn.index)
  apply ((hb.add (UnaryFn.const 1)).find cmp).of_eq
  intro z
  simp [read,Function.comp_def]
theorem exact_padded {bound : W→ℕ} {raw : W→W} (z : W) (v k : ℕ)
    (fits : v<2^k) (cap : v≤bound z) (spells : raw z=SpernerKuhnFixedWidthBitsRAM.bits v k) :
    read bound raw z=v := by
  have eqn : KuhnCoordinateField.minimal (raw z)=v.bits := by
    rw [spells,KuhnCoordinateField.minimal_padded _ _ fits]
  apply (List.findIdx_eq (by simpa using Nat.lt_succ_of_le cap)).mpr
  constructor
  · simpa only [List.getElem_range,decide_eq_true_eq] using eqn
  · intro i hi
    simp only [List.getElem_range,decide_eq_false_iff_not,eqn]
    intro e
    have h:=congrArg Nat.fromBitsLE e
    simp only [Nat.fromBitsLE_bits] at h
    omega
end FairDivision.FE.MixedManna.KuhnBoundedField
