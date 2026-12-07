import ArithmeticPrograms.CircuitCompiler.StdBitblastVectorBounds
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Mul
import Mathlib.Tactic

/-!
# Polynomial node bound for Std's actual multiplier

A constant shift only rewires existing bits. Each multiplier iteration
uses that shift, the existing ripple-carry adder, and a three-node-per-bit
conditional. Counting those actual operations gives a quadratic upper
bound without replacing the upstream multiplication algorithm.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.StdBitblastMultiplyBounds

open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast
open FairDivision.Optimization.StdBitblastNodeBounds
open FairDivision.Optimization.StdBitblastVectorBounds

variable {α : Type} [Hashable α] [DecidableEq α]

/-- Constant shifts produce only references to old bits or old constants. -/
theorem shiftConst_go_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w)
    (distance curr : ℕ) (hcurr : curr ≤ w) (acc : AIG.RefVec aig curr) :
    (blastShiftLeftConst.go aig input distance curr hcurr acc).aig.decls.size = aig.decls.size := by
  rw [blastShiftLeftConst.go]
  split
  next hlt =>
    split
    · exact shiftConst_go_size aig input distance (curr + 1) (by omega)
        (acc.push (aig.mkConstCached false))
    · exact shiftConst_go_size aig input distance (curr + 1) (by omega)
        (acc.push (input.get (curr - distance) (by omega)))
  next hstop => rfl
termination_by w - curr

theorem shiftConst_size {w : ℕ} (aig : AIG α) (target : AIG.ShiftTarget aig w) :
    (blastShiftLeftConst aig target).aig.decls.size = aig.decls.size := by
  simpa only [blastShiftLeftConst] using shiftConst_go_size aig target.vec target.distance 0 (by omega) _

/-- Each actual remaining multiplication round adds at most 15w nodes. -/
theorem mul_go_size {w : ℕ} (aig : AIG α) (left right : AIG.RefVec aig w)
    (curr : ℕ) (acc : AIG.RefVec aig w) :
    (blastMul.go aig left right curr acc).aig.decls.size ≤
      aig.decls.size + 15 * w * (w - curr) := by
  rw [blastMul.go]
  split
  next hlt =>
    split
    next hConstant =>
      have hRest := mul_go_size aig left right (curr + 1) acc
      have hDiff : w - (curr + 1) ≤ w - curr := Nat.sub_le_sub_left (by omega) w
      exact hRest.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (15 * w) hDiff) _)
    next hVariable =>
      let shifted := blastShiftLeftConst aig ⟨left, curr⟩
      let hShift := AIG.LawfulVecOperator.le_size (f := blastShiftLeftConst) aig ⟨left, curr⟩
      let left₁ := left.cast hShift
      let right₁ := right.cast hShift
      let acc₁ := acc.cast hShift
      let added := blastAdd shifted.aig ⟨acc₁, shifted.vec⟩
      let hAdd := AIG.LawfulVecOperator.le_size (f := blastAdd) shifted.aig ⟨acc₁, shifted.vec⟩
      let left₂ := left₁.cast hAdd
      let right₂ := right₁.cast hAdd
      let acc₂ := acc₁.cast hAdd
      let selected := AIG.RefVec.ite added.aig ⟨right₂.get curr hlt, added.vec, acc₂⟩
      let hSelect := AIG.LawfulVecOperator.le_size (f := AIG.RefVec.ite) added.aig
        ⟨right₂.get curr hlt, added.vec, acc₂⟩
      have hbShift := shiftConst_size aig ⟨left, curr⟩
      have hbAdd := blastAdd_size shifted.aig ⟨acc₁, shifted.vec⟩
      have hbSelect := ite_size added.aig ⟨right₂.get curr hlt, added.vec, acc₂⟩
      have hRest := mul_go_size selected.aig (left₂.cast hSelect) (right₂.cast hSelect)
        (curr + 1) selected.vec
      have hDiff : w - curr = (w - (curr + 1)) + 1 := by omega
      dsimp only [shifted, added, selected] at *
      nlinarith
  next hstop => simp
termination_by w - curr

/-- The literal existing multiplier has a uniform quadratic node envelope. -/
theorem mul_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastMul aig input).aig.decls.size ≤ aig.decls.size + 20 * (w + 1) ^ 2 := by
  have hBlast (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
      (blastMul.blast aig input).aig.decls.size ≤ aig.decls.size + 20 * (w + 1) ^ 2 := by
    unfold blastMul.blast
    split
    next hz => simp
    next hn =>
      let zero := blastConst aig (0 : BitVec w)
      let first := AIG.RefVec.ite aig ⟨input.rhs.get 0 (by omega), input.lhs, zero⟩
      let hFirst := AIG.LawfulVecOperator.le_size (f := AIG.RefVec.ite) aig
        ⟨input.rhs.get 0 (by omega), input.lhs, zero⟩
      have hbFirst := ite_size aig ⟨input.rhs.get 0 (by omega), input.lhs, zero⟩
      have hRest := mul_go_size first.aig (input.lhs.cast hFirst) (input.rhs.cast hFirst) 1 first.vec
      have hDiff : w - 1 ≤ w := Nat.sub_le _ _
      dsimp only [first] at *
      nlinarith
  unfold blastMul
  split <;> exact hBlast _ _

end FairDivision.Optimization.StdBitblastMultiplyBounds
