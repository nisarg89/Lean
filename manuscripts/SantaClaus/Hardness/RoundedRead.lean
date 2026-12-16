import SantaClaus.Hardness.UtilityMachine
import SantaClaus.Hardness.ScoreVerifier

/-! Extract one integer contribution from a rational word. -/
noncomputable section
namespace SantaClaus.PromiseTest
open Complexity FairDivision.Optimization UniformLaxProgramFP Capped SlotWords
open scoped Classical

def stop (D : ℕ) (x : Word) (j : ℕ) :=
  j = D ∨ ¬ratLE (numeric (j+1)) (ratOp .mul (numeric D) x)

def readUnits (D : ℕ) (x : Word) :=
  (List.range (D+1)).findIdx fun j => decide (stop D x j)

theorem readUnits_fp {D : Word → ℕ} {x : Word → Word} (hd : UnaryFn D) (hx : x ∈ FP) :
    UnaryFn (fun z => readUnits (D z) (x z)) := by
  have hmul := ratOp_fp .mul (numeric_fp hd) hx
  have hstop : FPPred (fun w => stop (D (pairFst w)) (x (pairFst w)) (pairSnd w).length) :=
    (FPPred.eq UnaryFn.index hd.lift).or (ratLE_fp
      (numeric_fp (UnaryFn.index.add (UnaryFn.const 1)))
      (mem_FP_comp Cobham.fstBlock_mem_FP hmul)).not
  apply ((hd.add (UnaryFn.const 1)).find hstop).of_eq
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,readUnits]

theorem readUnits_exact (D : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    readUnits D (ratBits x) = roundedUnits D x := by
  have hstop (i : ℕ) : stop D (ratBits x) i ↔ i = D ∨ ⌊(D:ℚ)*x⌋₊ ≤ i := by
    rw [stop,numeric_exact,numeric_exact,ratOp_exact,ratLE_exact]
    change i = D ∨ ¬((i+1:ℕ):ℚ) ≤ (D:ℚ)*x ↔ _
    rw [←Nat.le_floor_iff (mul_nonneg (by positivity) hx)]
    omega
  have hle : roundedUnits D x ≤ D := min_le_left _ _
  apply (List.findIdx_eq (by rw [List.length_range]; omega)).mpr
  constructor
  · simp only [List.getElem_range,decide_eq_true_eq,hstop,roundedUnits]
    omega
  · intro j hj
    simp only [List.getElem_range,decide_eq_false_iff_not,hstop]
    unfold roundedUnits at hj
    omega

end SantaClaus.PromiseTest
