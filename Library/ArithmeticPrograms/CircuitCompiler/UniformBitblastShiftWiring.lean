import ArithmeticPrograms.CircuitCompiler.UniformBitblastSubtraction

/-! Literal graph/reference agreement for the multiplier's constant shift. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBitblastShiftWiring

open Std.Sat AIGRawBuilder UniformAIG UniformBitblastMapNative
open Std.Tactic.BVDecide.BVExpr.bitblast

variable {K U : ℕ}

theorem shift_go_graph (aig : AIG (Fin K)) (input : AIG.RefVec aig U)
    (distance curr : ℕ) (hc : curr ≤ U) (acc : AIG.RefVec aig curr) :
    (blastShiftLeftConst.go aig input distance curr hc acc).aig = aig := by
  unfold blastShiftLeftConst.go
  split
  next h =>
    split
    · exact shift_go_graph aig input distance (curr + 1) (by omega)
        (acc.push (aig.mkConstCached false))
    · exact shift_go_graph aig input distance (curr + 1) (by omega)
        (acc.push (input.get (curr - distance) (by omega)))
  next h => rfl
termination_by U - curr

@[simp] theorem shift_graph (aig : AIG (Fin K)) (input : AIG.RefVec aig U) (d : ℕ) :
    (blastShiftLeftConst aig ⟨input, d⟩).aig = aig := by
  exact shift_go_graph aig input d 0 (by omega) (.emptyWithCapacity U)

theorem shift_go_address (aig : AIG (Fin K)) (input : AIG.RefVec aig U)
    (distance curr : ℕ) (hc : curr ≤ U) (acc : AIG.RefVec aig curr) (i : Fin U) :
    (writeRef ((blastShiftLeftConst.go aig input distance curr hc acc).vec.get i.val i.isLt)).val =
      if h : i.val < curr then (writeRef (acc.get i.val h)).val
      else if hd : i.val < distance then 0
      else (writeRef (input.get (i.val - distance) (by omega))).val := by
  let address (entry : AIG.RefVecEntry (Fin K) U) : Nat :=
    (writeRef (entry.vec.get i.val i.isLt)).val
  change address (blastShiftLeftConst.go aig input distance curr hc acc) = _
  by_cases h : curr < U
  · by_cases hDist : curr < distance
    · have hStep : blastShiftLeftConst.go aig input distance curr hc acc =
          blastShiftLeftConst.go aig input distance (curr + 1) (by omega)
            (acc.push (aig.mkConstCached false)) := by
        rw [blastShiftLeftConst.go, dite_eq_left h, dite_eq_left hDist]
      rw [hStep]
      dsimp only [address]
      rw [shift_go_address]
      by_cases hOld : i.val < curr
      · simp [hOld, show i.val < curr + 1 by omega, AIG.RefVec.get_push_ref_lt]
      · by_cases hEq : i.val = curr
        · simp [hOld, hEq, hDist, AIG.RefVec.get_push_ref_eq, AIG.mkConstCached, writeRef, fanin_mk_value]
        · simp [hOld, show ¬ i.val < curr + 1 by omega]
    · have hStep : blastShiftLeftConst.go aig input distance curr hc acc =
          blastShiftLeftConst.go aig input distance (curr + 1) (by omega)
            (acc.push (input.get (curr - distance) (by omega))) := by
        rw [blastShiftLeftConst.go, dite_eq_left h, dite_eq_right hDist]
      rw [hStep]
      dsimp only [address]
      rw [shift_go_address]
      by_cases hOld : i.val < curr
      · simp [hOld, show i.val < curr + 1 by omega, AIG.RefVec.get_push_ref_lt]
      · by_cases hEq : i.val = curr
        · simp [hOld, hEq, hDist, AIG.RefVec.get_push_ref_eq]
        · simp [hOld, show ¬ i.val < curr + 1 by omega]
  · have hEnd : curr = U := by omega
    subst curr
    have hStep : blastShiftLeftConst.go aig input distance U hc acc = ⟨aig, acc⟩ := by
      rw [blastShiftLeftConst.go, dite_eq_right h]
    rw [hStep]
    simp [address, i.isLt]
termination_by U - curr

@[simp] theorem shift_address (aig : AIG (Fin K)) (input : AIG.RefVec aig U) (d : ℕ) (i : Fin U) :
    (writeRef ((blastShiftLeftConst aig ⟨input, d⟩).vec.get i.val i.isLt)).val =
      if hd : i.val < d then 0 else (writeRef (input.get (i.val - d) (by omega))).val := by
  simpa [blastShiftLeftConst] using
    shift_go_address aig input d 0 (by omega) (.emptyWithCapacity U) i

end FairDivision.Optimization.UniformBitblastShiftWiring
