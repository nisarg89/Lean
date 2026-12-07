import ArithmeticPrograms.CircuitCompiler.UniformBitblastAddition

/-!
# Literal wiring of Std's vector complement

Complementing a vector changes only the fanin polarity. These statements
identify the actual graph and every actual output reference, rather than
using semantic equality of the resulting Boolean functions.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBitblastNotWiring

open Std.Sat AIGRawBuilder UniformAIG UniformBitblastMapNative
open Std.Tactic.BVDecide.BVExpr.bitblast

variable {K U : ℕ}

private theorem cast_same {aig : AIG (Fin K)} (v : AIG.RefVec aig U)
    (h : aig.decls.size ≤ aig.decls.size) : v.cast h = v := by
  cases v
  rfl

theorem mapNot_go_graph (aig : AIG (Fin K)) (curr : ℕ) (hc : curr ≤ U)
    (acc : AIG.RefVec aig curr) (input : AIG.RefVec aig U) :
    (AIG.RefVec.map.go aig curr hc acc input AIG.mkNotCached).aig = aig := by
  by_cases h : curr < U
  · rw [AIG.RefVec.map.go, dite_eq_left h]
    simp only [AIG.mkNotCached]
    change (AIG.RefVec.map.go aig (curr + 1) _
      ((acc.cast le_rfl).push (input.get curr h).not)
      (input.cast le_rfl) AIG.mkNotCached).aig = aig
    rw [cast_same acc, cast_same input]
    exact mapNot_go_graph aig (curr + 1) (by omega) (acc.push (input.get curr h).not) input
  · rw [AIG.RefVec.map.go, dite_eq_right h]
termination_by U - curr

/-- A complemented vector keeps the complete cached graph, including the
cache itself; equal declaration counts alone would not suffice here. -/
@[simp] theorem blastNot_graph (aig : AIG (Fin K)) (input : AIG.RefVec aig U) :
    (blastNot aig input).aig = aig := by
  exact mapNot_go_graph aig 0 (by omega) (.emptyWithCapacity U) input

theorem mapNot_go_address (aig : AIG (Fin K)) (curr : ℕ) (hc : curr ≤ U)
    (acc : AIG.RefVec aig curr) (input : AIG.RefVec aig U) (i : Fin U) :
    (writeRef ((AIG.RefVec.map.go aig curr hc acc input AIG.mkNotCached).vec.get i.val i.isLt)).val =
      if h : i.val < curr then (writeRef (acc.get i.val h)).val
      else flip (writeRef (input.get i.val i.isLt)).val := by
  by_cases h : curr < U
  · rw [AIG.RefVec.map.go, dite_eq_left h]
    simp only [AIG.mkNotCached]
    change (writeRef ((AIG.RefVec.map.go aig (curr + 1) _
      ((acc.cast le_rfl).push (input.get curr h).not)
      (input.cast le_rfl) AIG.mkNotCached).vec.get i.val i.isLt)).val = _
    rw [cast_same acc, cast_same input]
    rw [show (writeRef ((AIG.RefVec.map.go aig (curr + 1) (by omega)
        (acc.push (input.get curr h).not) input AIG.mkNotCached).vec.get i.val i.isLt)).val = _ from
      mapNot_go_address aig (curr + 1) (by omega) (acc.push (input.get curr h).not) input i]
    by_cases hi : i.val < curr
    · simp [hi, show i.val < curr + 1 by omega, AIG.RefVec.get_push_ref_lt]
    · by_cases he : i.val = curr
      · simp [hi, show i.val < curr + 1 by omega,
          AIG.RefVec.get_push_ref_eq' _ _ _ he, writeRef_not, he]
      · simp [hi, show ¬ i.val < curr + 1 by omega]
  · rw [AIG.RefVec.map.go, dite_eq_right h]
    have hEq : curr = U := by omega
    subst curr
    simp [i.isLt]
termination_by U - curr

@[simp] theorem blastNot_address (aig : AIG (Fin K)) (input : AIG.RefVec aig U) (i : Fin U) :
    (writeRef ((blastNot aig input).vec.get i.val i.isLt)).val =
      flip (writeRef (input.get i.val i.isLt)).val := by
  simpa [blastNot, AIG.RefVec.map] using
    mapNot_go_address aig 0 (by omega) (.emptyWithCapacity U) input i

@[simp] theorem blastNot_addresses (aig : AIG (Fin K)) (input : AIG.RefVec aig U) :
    vectorAddresses (blastNot aig input).vec = (vectorAddresses input).map flip := by
  apply List.ext_getElem
  · simp [vectorAddresses]
  · intro i hi hj
    have hiU : i < U := by simpa only [vectorAddresses_length] using hi
    have hiInput : i < (vectorAddresses input).length := by
      simpa only [vectorAddresses_length] using hiU
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hiInput]
    exact (vectorAddresses_get (blastNot aig input).vec ⟨i, hiU⟩).trans
      ((blastNot_address aig input ⟨i, hiU⟩).trans
        (congrArg UniformAIG.flip (vectorAddresses_get input ⟨i, hiU⟩).symm))

/-- Reading back any vector's own literal fanins returns that vector. -/
@[simp] theorem read_write_vector (aig : AIG (Fin K)) (v : AIG.RefVec aig U) :
    readWord aig (writeWord v) = v := by
  cases v with
  | mk refs h =>
      unfold readWord
      congr 1
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_ofFn]
      have hValid : validWire aig (writeWord (⟨refs, h⟩ : AIG.RefVec aig U) ⟨i, hi⟩) := h hi
      rw [readRef, dite_eq_left hValid]
      change AIG.Fanin.mk refs[i].gate refs[i].invert = refs[i]
      exact congrArg AIG.Fanin.ofRaw
        ((fanin_mk_value refs[i].gate refs[i].invert).trans (fanin_value refs[i]).symm)

@[simp] theorem read_write_wire (aig : AIG (Fin K)) (r : AIG.Ref aig) :
    readRef aig (writeRef r) = r := read_write_ref r

end FairDivision.Optimization.UniformBitblastNotWiring
