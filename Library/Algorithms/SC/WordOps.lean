import Algorithms.SC.LPWriter

/-! Emitting framed arrays and computing on framed rational words. -/
noncomputable section
namespace SantaClaus
open Complexity FairDivision.Optimization
open UniformLaxProgramFP RationalWordOpsFP
open scoped Classical

theorem emit_frames (count : Word → ℕ) (entry : Word → Word) (z : Word)
    {n : ℕ} (f : Fin n → Word) (hc : count z = n)
    (he : ∀ i : Fin n, entry (child z i.val) = f i) :
    emit count (fun w => frame (entry w)) z = tab f := by
  have hmap : (List.range n).map (fun i => entry (child z i)) = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hd : i < n := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact he ⟨i, hd⟩
  rw [emit, hc, tab, pack, ← hmap, List.flatMap_map]

def ratOp (op : RationalWordOpsFP.Op) (x y : Word) : Word :=
  recoverRat (RationalWordOpsFP.run op (rationalFields x) (rationalFields y))

def ratLE (x y : Word) : Prop := RationalWordOrderFP.le (rationalFields x) (rationalFields y)

theorem ratOp_fp (op : RationalWordOpsFP.Op) {x y : Word → Word}
    (hx : x ∈ FP) (hy : y ∈ FP) : (fun w => ratOp op (x w) (y w)) ∈ FP := by
  have m := RationalWordOpsFP.run_mem_FP op (mem_FP_comp hx rationalFields_fp)
    (mem_FP_comp hy rationalFields_fp)
  have h := mem_FP_comp m recoverRat_fp
  exact h

theorem ratOp_exact (op : RationalWordOpsFP.Op) (a b : ℚ) :
    ratOp op (ratBits a) (ratBits b) = ratBits (op.eval a b) := by
  rw [ratOp, rationalFields_ratBits, rationalFields_ratBits, run_rat, recoverRat_rat]

theorem ratLE_fp {x y : Word → Word} (hx : x ∈ FP) (hy : y ∈ FP) :
    FPPred fun w => ratLE (x w) (y w) := by
  have h := RationalWordOrderFP.le_pred (mem_FP_comp hx rationalFields_fp)
    (mem_FP_comp hy rationalFields_fp)
  exact h

theorem ratLE_exact (a b : ℚ) : ratLE (ratBits a) (ratBits b) ↔ a ≤ b := by
  rw [ratLE, rationalFields_ratBits, rationalFields_ratBits, RationalWordOrderFP.le_exact]

def ratMin (x y : Word) : Word := if ratLE x y then x else y

theorem ratMin_fp {x y : Word → Word} (hx : x ∈ FP) (hy : y ∈ FP) :
    (fun w => ratMin (x w) (y w)) ∈ FP := by
  exact (ratLE_fp hx hy).ite_mem_FP hx hy

theorem ratMin_exact (a b : ℚ) : ratMin (ratBits a) (ratBits b) = ratBits (min a b) := by
  rw [ratMin, min_def]
  split_ifs with h h' h'
  · rfl
  · exact (h' ((ratLE_exact a b).mp h)).elim
  · exact (h ((ratLE_exact a b).mpr h')).elim
  · rfl

end SantaClaus
