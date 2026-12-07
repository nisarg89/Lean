import ArithmeticPrograms.CircuitCompiler.UniformBitblastShiftWiring

/-!
# Native optimized multiplier prefix states

Each productive round performs the actual Std constant shift, optimized
addition, then vector conditional. Known false multiplier bits skip all
three calls. The room invariant reserves the precise remaining 15U-node
round budget, leaving linear room for the two inner word operations.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBitblastMultiplyNative

open Std.Sat AIGRawBuilder UniformAIG UniformNatTable UniformCompilerTemplate
open Std.Tactic.BVDecide.BVExpr.bitblast
open UniformBitblastFrames UniformBitblastMapNative UniformBitblastMapCorrectness
open UniformBitblastScalar UniformBitblastShiftWiring
open Complexity

abbrev Word := List Bool
variable {K U W : ℕ}

structure State (K U : ℕ) where
  aig : AIG (Fin K)
  curr : ℕ
  bounded : curr ≤ U
  lhs : AIG.RefVec aig U
  rhs : AIG.RefVec aig U
  acc : AIG.RefVec aig U

def State.shifted (s : State K U) : AIG.RefVecEntry (Fin K) U :=
  blastShiftLeftConst s.aig ⟨s.lhs, s.curr⟩

def State.shiftLE (s : State K U) : s.aig.decls.size ≤ s.shifted.aig.decls.size :=
  AIG.LawfulVecOperator.le_size (f := blastShiftLeftConst) s.aig ⟨s.lhs, s.curr⟩

def State.added (s : State K U) : AIG.RefVecEntry (Fin K) U :=
  blastAdd s.shifted.aig ⟨s.acc.cast s.shiftLE, s.shifted.vec⟩

def State.addLE (s : State K U) : s.shifted.aig.decls.size ≤ s.added.aig.decls.size :=
  AIG.LawfulVecOperator.le_size (f := blastAdd) s.shifted.aig
    ⟨s.acc.cast s.shiftLE, s.shifted.vec⟩

def State.selected (s : State K U) (h : s.curr < U) : AIG.RefVecEntry (Fin K) U :=
  AIG.RefVec.ite s.added.aig
    ⟨((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h,
      s.added.vec, (s.acc.cast s.shiftLE).cast s.addLE⟩

def State.selectLE (s : State K U) (h : s.curr < U) :
    s.added.aig.decls.size ≤ (s.selected h).aig.decls.size :=
  AIG.LawfulVecOperator.le_size (f := AIG.RefVec.ite) s.added.aig
    ⟨((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h,
      s.added.vec, (s.acc.cast s.shiftLE).cast s.addLE⟩

def State.round (s : State K U) (h : s.curr < U) : State K U :=
  ⟨(s.selected h).aig, s.curr + 1, by omega,
    ((s.lhs.cast s.shiftLE).cast s.addLE).cast (s.selectLE h),
    ((s.rhs.cast s.shiftLE).cast s.addLE).cast (s.selectLE h), (s.selected h).vec⟩

def State.step (s : State K U) : State K U :=
  if h : s.curr < U then
    if s.aig.isConstant (s.rhs.get s.curr h) false then
      { s with curr := s.curr + 1, bounded := by omega }
    else s.round h
  else s

def State.finish (s : State K U) : AIG.RefVecEntry (Fin K) U :=
  blastMul.go s.aig s.lhs s.rhs s.curr s.acc

def Matches (q : Word) (s : State K U) : Prop :=
  UniformVectorTable.requestWidth q = U ∧
    (∀ i : Fin U, UniformVectorTable.left q i.val = (writeRef (s.lhs.get i.val i.isLt)).val) ∧
    (∀ i : Fin U, UniformVectorTable.right q i.val = (writeRef (s.rhs.get i.val i.isLt)).val)

def State.code (q : Word) (W : ℕ) (s : State K U) : Word :=
  pack q s.curr 0 (pair (vectorCode W s.acc) (UniformAIG.encode W s.aig))

def Room (W : ℕ) (s : State K U) : Prop :=
  K + U + 2 * (s.aig.decls.size + 15 * U * (U - s.curr) + 24 * U + 40) ≤ W

theorem shifted_size (s : State K U) : s.shifted.aig.decls.size = s.aig.decls.size := by
  exact StdBitblastMultiplyBounds.shiftConst_size s.aig ⟨s.lhs, s.curr⟩

theorem added_size (s : State K U) : s.added.aig.decls.size ≤ s.aig.decls.size + 12 * U := by
  have h := StdBitblastNodeBounds.blastAdd_size s.shifted.aig
    ⟨s.acc.cast s.shiftLE, s.shifted.vec⟩
  simpa [State.added, shifted_size] using h

theorem round_size (s : State K U) (h : s.curr < U) :
    (s.round h).aig.decls.size ≤ s.aig.decls.size + 15 * U := by
  have hA := added_size s
  have hS := StdBitblastVectorBounds.ite_size s.added.aig
    ⟨((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h,
      s.added.vec, (s.acc.cast s.shiftLE).cast s.addLE⟩
  change (s.selected h).aig.decls.size ≤ _
  dsimp only [State.selected] at *
  omega

theorem step_room (s : State K U) (hRoom : Room W s) : Room W s.step := by
  unfold State.step
  split
  next h =>
    split
    next hFalse =>
      have hDiff : U - s.curr = (U - (s.curr + 1)) + 1 := by omega
      dsimp [Room] at hRoom ⊢
      nlinarith
    next hLive =>
      have hSize := round_size s h
      have hDiff : U - s.curr = (U - (s.curr + 1)) + 1 := by omega
      have hSize' : (s.selected h).aig.decls.size ≤ s.aig.decls.size + 15 * U := hSize
      dsimp only [Room, State.round] at hRoom ⊢
      have hReserve : 15 * U * (U - (s.curr + 1) + 1) =
          15 * U * (U - (s.curr + 1)) + 15 * U := by rw [Nat.mul_add, Nat.mul_one]
      rw [hDiff, hReserve] at hRoom
      omega
  next h => exact hRoom

theorem step_matches (q : Word) (s : State K U) (hMatch : Matches q s) : Matches q s.step := by
  unfold State.step
  split
  · split
    · exact hMatch
    · simpa only [Matches, State.round, AIG.RefVec.get_cast, UniformBitblastMapNative.writeRef_cast]
        using hMatch
  · exact hMatch

@[simp] theorem step_curr (s : State K U) : s.step.curr = min U (s.curr + 1) := by
  unfold State.step
  split
  · split <;> simp [State.round, min_eq_right (by omega : s.curr + 1 ≤ U)]
  · have hEnd : s.curr = U := by have := s.bounded; omega
    simp [hEnd]

theorem iterate_curr (s : State K U) (n : ℕ) : (State.step^[n] s).curr = min U (s.curr + n) := by
  induction n with
  | zero => simp [s.bounded]
  | succ n ih => rw [Function.iterate_succ_apply', step_curr, ih]; omega

theorem iterate_room (s : State K U) (h : Room W s) (n : ℕ) : Room W (State.step^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_room _ ih

theorem iterate_matches (q : Word) (s : State K U) (h : Matches q s) (n : ℕ) : Matches q (State.step^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_matches _ _ ih

theorem finish_step (s : State K U) : s.step.finish = s.finish := by
  by_cases h : s.curr < U
  · by_cases hFalse : s.aig.isConstant (s.rhs.get s.curr h) false = true
    · have hStep : s.step = { s with curr := s.curr + 1, bounded := by omega } := by
        simp only [State.step, dite_eq_left h, if_pos hFalse]
      rw [hStep]
      conv_rhs => rw [State.finish, blastMul.go, dite_eq_left h, if_pos hFalse]
      rfl
    · have hStep : s.step = s.round h := by
        simp only [State.step, dite_eq_left h, if_neg hFalse]
      rw [hStep]
      conv_rhs => rw [State.finish, blastMul.go, dite_eq_left h, if_neg hFalse]
      rfl
  · have hStep : s.step = s := by simp only [State.step, dite_eq_right h]
    rw [hStep]

theorem finish_iterate (s : State K U) (n : ℕ) : (State.step^[n] s).finish = s.finish := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', finish_step, ih]

theorem code_length_le_cap (q : Word) (s : State K U) (hRoom : Room W s) (hW : W ≤ q.length) :
    (s.code q W).length ≤ cap q := by
  have hU : U ≤ W := by unfold Room at hRoom; omega
  have hSize : s.aig.decls.size ≤ W := by unfold Room at hRoom; omega
  have hW2 := Nat.mul_le_mul hW hW
  have hN : 1 ≤ (q.length + 1)^2 := Nat.one_le_pow 2 _ (by omega)
  have hPow := Nat.mul_le_mul_left ((q.length+1)^2) hN
  simp only [State.code, pack_length, pair_length, vectorCode, vector_encoded_length,
    vectorAddresses_length, UniformAIG.encoded_length, cap]
  nlinarith [s.bounded]

end FairDivision.Optimization.UniformBitblastMultiplyNative
