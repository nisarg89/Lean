import ArithmeticPrograms.CircuitCompiler.RationalAIGProgram

/-!
# Full scoped-program correctness at the doubled working width

The width premise in the address-order induction is discharged below by the
program's literal rawWidth recurrence. It is a recurrence on uncancelled
fields, not a height estimate on reduced rational values. Thus intermediate
comparison crossproducts cannot overflow.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGProgram

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE

variable {α : Type} [Hashable α] [DecidableEq α] {inputs outputs cells : ℕ}

theorem snapshot_width (p : Program inputs outputs cells) (iv : Fin inputs → Fraction)
    (W : ℕ) (hW : 1 ≤ W) (hv : ∀ i, (p.evalCell iv i).width ≤ W)
    (k : ℕ) (i : Fin cells) : (snapshot p iv k i).width ≤ W := by
  unfold snapshot
  split
  · exact hv i
  · simpa [Fraction.width, Fraction.zero] using hW

theorem prefix_correct (p : Program inputs outputs cells) (hp : p.WellScoped)
    (W : ℕ) (hW : 1 ≤ W)
    (input : Fin inputs → FractionRegister (workingWidth W))
    (aig : AIG α) (assign : α → Bool) (iv : Fin inputs → Fraction)
    (hi : ∀ j, RepresentsFraction aig assign (input j) (encode (iv j)))
    (hv : ∀ i, (p.evalCell iv i).width ≤ W) (k : ℕ) :
    ∀ i, RepresentsFraction («prefix» p input k aig).2 assign
      ((«prefix» p input k aig).1 i) (encode (snapshot p iv k i)) := by
  induction k with
  | zero =>
      intro i
      have hz := (FractionExpr.literal (encode (w := workingWidth W) Fraction.zero)).compile_correct
        aig assign (denoteWire aig assign) (wordValue aig assign) ⟨trivial, trivial, trivial⟩
      rw [prefix_zero_eq]
      simpa only [snapshot, Nat.not_lt_zero, if_false, eval_literal] using hz
  | succ k ih =>
      let old := «prefix» p input k aig
      have hpOld := prefix_prefix p input k aig
      have hInput : ∀ j, RepresentsFraction old.2 assign (input j) (encode (iv j)) :=
        fun j => fraction_frame hpOld assign _ _ (hi j)
      by_cases hk : k < cells
      · let i : Fin cells := ⟨k, hk⟩
        let op := p.code i
        let step := RationalAIGInstruction.compile op input old.1 old.2
        have hw : ∀ j, (snapshot p iv k j).numerator < 2 ^ workingWidth W := by
          intro j
          exact (field_lt (snapshot_width p iv W hW hv k j)).1.trans_le
            (Nat.pow_le_pow_right (by decide) (by unfold workingWidth; omega))
        have hcross : ∀ a b, (snapshot p iv k a).numerator *
            (snapshot p iv k b).denominator < 2 ^ workingWidth W := by
          intro a b
          exact (cross_lt (snapshot_width p iv W hW hv k a)
            (snapshot_width p iv W hW hv k b)).1
        have hStep := RationalAIGInstruction.compile_correct op input old.1 old.2 assign
          iv (snapshot p iv k) hInput ih hw hcross
        have hValue : op.eval iv (snapshot p iv k) = p.evalCell iv i :=
          instruction_snapshot p hp iv i
        rw [hValue] at hStep
        have hpStep := RationalAIGInstruction.compile_prefix op input old.1 old.2
        intro j
        rw [prefix_succ_eq p input k hk aig]
        change RepresentsFraction step.2 assign
          (Function.update old.1 i step.1 j) (encode (snapshot p iv (k + 1) j))
        rw [snapshot_step p iv k hk]
        change RepresentsFraction step.2 assign (Function.update old.1 i step.1 j)
          (encode (Function.update (snapshot p iv k) i (p.evalCell iv i) j))
        by_cases hj : j = i
        · rw [hj, Function.update_self, Function.update_self]
          exact hStep
        · simp only [Function.update_of_ne hj]
          exact fraction_frame hpStep assign _ _ (ih j)
      · intro j
        have hSame : snapshot p iv (k + 1) j = snapshot p iv k j := by
          have hj : j.val < k := by omega
          simp [snapshot, hj, show j.val < k + 1 by omega]
        rw [prefix_succ_outside_eq p input k hk aig, hSame]
        exact ih j

theorem compile_correct_of_width (p : Program inputs outputs cells) (hp : p.WellScoped)
    (W : ℕ) (hW : 1 ≤ W)
    (input : Fin inputs → FractionRegister (workingWidth W))
    (aig : AIG α) (assign : α → Bool) (iv : Fin inputs → Fraction)
    (hi : ∀ j, RepresentsFraction aig assign (input j) (encode (iv j)))
    (hv : ∀ i, (p.evalCell iv i).width ≤ W) (o : Fin outputs) :
    RepresentsFraction (compile p input aig).2 assign ((compile p input aig).1 o)
      (encode (p.eval iv o)) := by
  have h := prefix_correct p hp W hW input aig assign iv hi hv cells (p.output o)
  rw [compile_eq]
  simpa only [snapshot, Program.eval, (p.output o).isLt, ite_true] using h

private theorem fold_max_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldr max 1 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

private theorem one_le_fold_max (l : List ℕ) : 1 ≤ l.foldr max 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih.trans (le_max_right _ _)

theorem one_le_rawWidth (p : Program inputs outputs cells) (W0 : ℕ) :
    1 ≤ p.rawWidth W0 := one_le_fold_max _

theorem widthAt_le_rawWidth (p : Program inputs outputs cells) (W0 : ℕ) (i : Fin cells) :
    p.widthAt W0 i ≤ p.rawWidth W0 := by
  apply fold_max_mem
  simp only [List.mem_ofFn]
  exact ⟨i, rfl⟩

theorem evalCell_le_rawWidth (p : Program inputs outputs cells) (hp : p.WellScoped)
    (iv : Fin inputs → Fraction) (W0 : ℕ) (hInput : ∀ j, (iv j).width ≤ W0)
    (i : Fin cells) : (p.evalCell iv i).width ≤ p.rawWidth W0 :=
  (p.evalCell_width_le hp iv W0 hInput i).trans (widthAt_le_rawWidth p W0 i)

/-- No semantic or width premise concerning internal cells remains. -/
theorem compile_correct (p : Program inputs outputs cells) (hp : p.WellScoped)
    (W0 : ℕ) (input : Fin inputs → FractionRegister (workingWidth (p.rawWidth W0)))
    (aig : AIG α) (assign : α → Bool) (iv : Fin inputs → Fraction)
    (hi : ∀ j, RepresentsFraction aig assign (input j) (encode (iv j)))
    (hInput : ∀ j, (iv j).width ≤ W0) (o : Fin outputs) :
    RepresentsFraction (compile p input aig).2 assign ((compile p input aig).1 o)
      (encode (p.eval iv o)) :=
  compile_correct_of_width p hp _ (one_le_rawWidth p W0) input aig assign iv hi
    (evalCell_le_rawWidth p hp iv W0 hInput) o

end FairDivision.Optimization.RationalAIGProgram
