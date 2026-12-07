import Std.Sat.AIG.If
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Add
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Carry
import Mathlib.Tactic

/-!
# Upper node bounds for the existing Std arithmetic bit-blasters

The upstream library supplies circuit construction, preserved prefixes,
and denotation. These lemmas count its actual cached constructors: each
cached AND adds at most one node, XOR at most three, and a full adder at
most twelve. Constant propagation and cache hits can only reduce the
counts. The existing ripple-carry constructor therefore adds at most
12w nodes; the carry-only constructor adds at most 6w.

No arithmetic circuit is reimplemented.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.StdBitblastNodeBounds

open Std.Sat Std.Tactic.BVDecide.BVExpr.bitblast

variable {α : Type} [Hashable α] [DecidableEq α]

/-- One actual cached gate is either reused, simplified, or appended. -/
theorem mkGateCached_go_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (AIG.mkGateCached.go aig input).aig.decls.size ≤ aig.decls.size + 1 := by
  simp only [AIG.mkGateCached.go]
  repeat' split
  all_goals simp

theorem mkGateCached_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkGateCached input).aig.decls.size ≤ aig.decls.size + 1 := by
  dsimp only [AIG.mkGateCached]
  split <;> exact mkGateCached_go_size _ _

theorem mkAtomCached_size (aig : AIG α) (atom : α) :
    (aig.mkAtomCached atom).aig.decls.size ≤ aig.decls.size + 1 := by
  simp only [AIG.mkAtomCached]
  split <;> simp

theorem mkAnd_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkAndCached input).aig.decls.size ≤ aig.decls.size + 1 :=
  mkGateCached_size aig input

theorem mkOr_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkOrCached input).aig.decls.size ≤ aig.decls.size + 1 := by
  simpa only [AIG.mkOrCached] using mkGateCached_size aig (input.invert true true)

/-- Three cached ANDs are exactly the upstream XOR construction. -/
theorem mkXor_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkXorCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  let first := aig.mkGateCached input
  let input' := input.cast (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) aig input)
  let second := first.aig.mkGateCached (input'.invert true true)
  let left := first.ref.cast
    (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) first.aig (input'.invert true true))
  let third := second.aig.mkGateCached ⟨left.not, second.ref.not⟩
  have h₁ := mkGateCached_size aig input
  have h₂ := mkGateCached_size first.aig (input'.invert true true)
  have h₃ := mkGateCached_size second.aig ⟨left.not, second.ref.not⟩
  change third.aig.decls.size ≤ aig.decls.size + 3
  dsimp only [first, second, third] at *
  omega

/-- The equality gate has the same three-AND budget. -/
theorem mkBEq_size (aig : AIG α) (input : AIG.BinaryInput aig) :
    (aig.mkBEqCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  let first := aig.mkGateCached (input.invert false true)
  let input' := input.cast
    (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) aig (input.invert false true))
  let second := first.aig.mkGateCached (input'.invert true false)
  let left := first.ref.cast
    (AIG.LawfulOperator.le_size (f := AIG.mkGateCached) first.aig (input'.invert true false))
  let third := second.aig.mkGateCached ⟨left.not, second.ref.not⟩
  have h₁ := mkGateCached_size aig (input.invert false true)
  have h₂ := mkGateCached_size first.aig (input'.invert true false)
  have h₃ := mkGateCached_size second.aig ⟨left.not, second.ref.not⟩
  change third.aig.decls.size ≤ aig.decls.size + 3
  dsimp only [first, second, third] at *
  omega

/-- The upstream conditional uses two ANDs and one OR. -/
theorem mkIf_size (aig : AIG α) (input : AIG.TernaryInput aig) :
    (aig.mkIfCached input).aig.decls.size ≤ aig.decls.size + 3 := by
  let first := aig.mkAndCached ⟨input.discr, input.lhs⟩
  let h₁ := AIG.LawfulOperator.le_size (f := AIG.mkAndCached) aig ⟨input.discr, input.lhs⟩
  let input' := input.cast h₁
  let negated := first.aig.mkNotCached input'.discr
  let h₂ := AIG.LawfulOperator.le_size (f := AIG.mkNotCached) first.aig input'.discr
  let input'' := input'.cast h₂
  let second := negated.aig.mkAndCached ⟨negated.ref, input''.rhs⟩
  let h₃ := AIG.LawfulOperator.le_size (f := AIG.mkAndCached) negated.aig ⟨negated.ref, input''.rhs⟩
  let left := (first.ref.cast h₂).cast h₃
  let third := second.aig.mkOrCached ⟨left, second.ref⟩
  have hb₁ := mkAnd_size aig ⟨input.discr, input.lhs⟩
  have hb₂ := mkAnd_size negated.aig ⟨negated.ref, input''.rhs⟩
  have hb₃ := mkOr_size second.aig ⟨left, second.ref⟩
  change third.aig.decls.size ≤ aig.decls.size + 3
  dsimp only [first, negated, second, third, AIG.mkNotCached] at *
  omega

/-- Two XORs give the full-adder output in six nodes. -/
theorem fullAdderOut_size (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderOut aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  let first := aig.mkXorCached ⟨input.lhs, input.rhs⟩
  let cin := input.cin.cast
    (AIG.LawfulOperator.le_size (f := AIG.mkXorCached) aig ⟨input.lhs, input.rhs⟩)
  have h₁ := mkXor_size aig ⟨input.lhs, input.rhs⟩
  have h₂ := mkXor_size first.aig ⟨first.ref, cin⟩
  change (first.aig.mkXorCached ⟨first.ref, cin⟩).aig.decls.size ≤ aig.decls.size + 6
  dsimp only [first] at *
  omega

/-- XOR, two ANDs and OR give the actual carry output in six nodes. -/
theorem fullAdderCarry_size (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdderCarry aig input).aig.decls.size ≤ aig.decls.size + 6 := by
  let first := aig.mkXorCached ⟨input.lhs, input.rhs⟩
  let h₁ := AIG.LawfulOperator.le_size (f := AIG.mkXorCached) aig ⟨input.lhs, input.rhs⟩
  let left := input.lhs.cast h₁
  let right := input.rhs.cast h₁
  let cin := input.cin.cast h₁
  let second := first.aig.mkAndCached ⟨first.ref, cin⟩
  let h₂ := AIG.LawfulOperator.le_size (f := AIG.mkAndCached) first.aig ⟨first.ref, cin⟩
  let third := second.aig.mkAndCached ⟨left.cast h₂, right.cast h₂⟩
  let h₃ := AIG.LawfulOperator.le_size (f := AIG.mkAndCached) second.aig ⟨left.cast h₂, right.cast h₂⟩
  let fourth := third.aig.mkOrCached ⟨second.ref.cast h₃, third.ref⟩
  have hb₁ := mkXor_size aig ⟨input.lhs, input.rhs⟩
  have hb₂ := mkAnd_size first.aig ⟨first.ref, cin⟩
  have hb₃ := mkAnd_size second.aig ⟨left.cast h₂, right.cast h₂⟩
  have hb₄ := mkOr_size third.aig ⟨second.ref.cast h₃, third.ref⟩
  change fourth.aig.decls.size ≤ aig.decls.size + 6
  dsimp only [first, second, third, fourth] at *
  omega

theorem fullAdder_size (aig : AIG α) (input : FullAdderInput aig) :
    (mkFullAdder aig input).aig.decls.size ≤ aig.decls.size + 12 := by
  have h₁ := fullAdderOut_size aig input
  have h₂ := fullAdderCarry_size (mkFullAdderOut aig input).aig
    (input.cast (AIG.LawfulOperator.le_size (f := mkFullAdderOut) aig input))
  simp only [mkFullAdder]
  omega

/-- Each actual remaining carry-adder iteration adds at most twelve nodes. -/
theorem blastAdd_go_size {w : ℕ} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : ℕ) (hcurr : curr ≤ w) (cin : AIG.Ref aig) (acc : AIG.RefVec aig curr) :
    (blastAdd.go aig lhs rhs curr hcurr cin acc).aig.decls.size ≤
      aig.decls.size + 12 * (w - curr) := by
  rw [blastAdd.go]
  split
  next hlt =>
    let step := mkFullAdder aig ⟨lhs.get curr hlt, rhs.get curr hlt, cin⟩
    have hStep := fullAdder_size aig ⟨lhs.get curr hlt, rhs.get curr hlt, cin⟩
    have hRest := blastAdd_go_size step.aig (lhs.cast step.hle) (rhs.cast step.hle)
      (curr + 1) (by omega) step.cout ((acc.cast step.hle).push step.out)
    dsimp only [step] at *
    omega
  next hstop => simp <;> omega
termination_by w - curr

theorem blastAdd_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastAdd aig input).aig.decls.size ≤ aig.decls.size + 12 * w := by
  unfold blastAdd
  split
  all_goals simp only [blastAdd.blast]
  all_goals simpa using blastAdd_go_size _ _ _ 0 (by omega) _ _

/-- Carry-only scans reuse the same carry gates and add at most six nodes
per position, including width zero. -/
theorem overflow_go_size {w : ℕ} (aig : AIG α) (lhs rhs : AIG.RefVec aig w)
    (curr : ℕ) (cin : AIG.Ref aig) :
    (mkOverflowBit.go aig lhs rhs curr cin).aig.decls.size ≤
      aig.decls.size + 6 * (w - curr) := by
  rw [mkOverflowBit.go]
  split
  next hlt =>
    let step := mkFullAdderCarry aig ⟨lhs.get curr hlt, rhs.get curr hlt, cin⟩
    let hStepLe := AIG.LawfulOperator.le_size (f := mkFullAdderCarry) aig
      ⟨lhs.get curr hlt, rhs.get curr hlt, cin⟩
    have hStep := fullAdderCarry_size aig ⟨lhs.get curr hlt, rhs.get curr hlt, cin⟩
    have hRest := overflow_go_size step.aig (lhs.cast hStepLe) (rhs.cast hStepLe) (curr + 1) step.ref
    dsimp only [step] at *
    omega
  next hstop => simp <;> omega
termination_by w - curr

theorem overflow_size (aig : AIG α) (input : OverflowInput aig) :
    (mkOverflowBit aig input).aig.decls.size ≤ aig.decls.size + 6 * input.w := by
  simpa only [mkOverflowBit, Nat.sub_zero] using
    overflow_go_size aig input.vec.lhs input.vec.rhs 0 input.cin

end FairDivision.Optimization.StdBitblastNodeBounds
