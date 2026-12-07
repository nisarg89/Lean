import Mathlib.Data.List.GetD
import ArithmeticPrograms.CircuitCompiler.UniformBitblastEquality
import Mathlib.Tactic

/-!
# Exact countKnown and operand-order optimization

The encoded scan inspects exactly the same declarations as Std's native
countKnown loop. In particular a constant's complemented polarity does not
change whether the bit is known. Equal counts take Std's swap branch. The
source request producer emits the exact corresponding raw-reference pair,
including all header fields.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace FairDivision.Optimization.UniformBitblastKnownOrder

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable
open UniformBitblastScalar UniformBitblastFrames UniformBitblastMapNative
open UniformBitblastMapCorrectness UniformCompilerTemplate

abbrev Word := List Bool
variable {K U W : ℕ}

local instance (z : Word) (r : ℕ) : Decidable (Known z r) :=
  inferInstanceAs (Decidable (slot z (1 + 4 * (r / 2)) = 0))

/-- Defined for every numeric index; only in-range positions contribute. -/
def nativeKnownTerm (aig : AIG (Fin K)) (v : AIG.RefVec aig U) (i : ℕ) : ℕ :=
  if hi : i < U then if aig.decls[(v.get i hi).gate]'(v.get i hi).hgate = .false then 1 else 0 else 0

/-- Native countKnown is exactly a finite sum, proved from its literal
index/accumulator recursion rather than a semantic known-bit criterion. -/
theorem countKnown_go_sum (aig : AIG (Fin K)) (v : AIG.RefVec aig U)
    (i acc : ℕ) (hi : i ≤ U) :
    AIG.RefVec.countKnown.go aig v i acc + (∑ j ∈ Finset.range i, nativeKnownTerm aig v j) =
      acc + (∑ j ∈ Finset.range U, nativeKnownTerm aig v j) := by
  have hInd : ∀ remaining : ℕ, ∀ i acc, U - i = remaining → i ≤ U →
      AIG.RefVec.countKnown.go aig v i acc + (∑ j ∈ Finset.range i, nativeKnownTerm aig v j) =
        acc + (∑ j ∈ Finset.range U, nativeKnownTerm aig v j) := by
    intro remaining
    induction remaining using Nat.strong_induction_on with
    | h remaining ih =>
        intro i acc hRem hi
        by_cases hIndex : i < U
        · have hSmaller : U - (i + 1) < remaining := by omega
          have hNextOne := ih (U - (i + 1)) hSmaller (i + 1) (acc + 1) rfl (by omega)
          have hNextZero := ih (U - (i + 1)) hSmaller (i + 1) acc rfl (by omega)
          rw [Finset.sum_range_succ] at hNextOne hNextZero
          rw [AIG.RefVec.countKnown.go]
          rw [dite_eq_left hIndex]
          cases hDecl : aig.decls[(v.refs[i]'(by simpa using hIndex)).gate]'(v.hrefs hIndex)
          all_goals simp [nativeKnownTerm, hIndex, hDecl, AIG.RefVec.get] at hNextOne hNextZero ⊢
          all_goals omega
        · have hEnd : i = U := by omega
          subst i
          rw [AIG.RefVec.countKnown.go, dite_eq_right (Nat.lt_irrefl U)]
  exact hInd (U - i) i acc rfl hi

theorem countKnown_eq_sum (aig : AIG (Fin K)) (v : AIG.RefVec aig U) :
    AIG.RefVec.countKnown aig v = ∑ i ∈ Finset.range U, nativeKnownTerm aig v i := by
  simpa [AIG.RefVec.countKnown] using countKnown_go_sum aig v 0 0 (by omega)

/-- Exact source/native known-count agreement for both request operands. -/
theorem countKnown_request (aig : AIG (Fin K)) (c : AIG.Ref aig) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 3 * U + 10) ≤ W) :
    UniformBitblast.countKnown false (UniformBitblastMapCorrectness.request W aig c lhs rhs) = AIG.RefVec.countKnown aig lhs ∧
      UniformBitblast.countKnown true (UniformBitblastMapCorrectness.request W aig c lhs rhs) = AIG.RefVec.countKnown aig rhs := by
  have hMatch := initial_matches aig c lhs rhs hRoom
  have hFits : Fits W aig := fits_of_size aig (by omega) (by omega)
  let q := UniformBitblastMapCorrectness.request W aig c lhs rhs
  have hGraph : pairFst q = UniformAIG.encode W aig := by
    simp only [q, UniformBitblastMapCorrectness.request, UniformVectorTable.request, pairFst_pair]
  have hKnown (v : AIG.RefVec aig U) (w : ℕ) (i : Fin U)
      (hEq : w = (writeRef (v.get i.val i.isLt)).val) :
      Known (pairFst q) w ↔ aig.decls[(v.get i.val i.isLt).gate]'(v.get i.val i.isLt).hgate = .false := by
    rw [hGraph, hEq, known_correct aig _ hFits]
  change UniformBitblast.countKnown false q = _ ∧ UniformBitblast.countKnown true q = _
  constructor
  · rw [UniformBitblast.countKnown, hMatch.1, countKnown_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := hKnown lhs (UniformVectorTable.left q i) ⟨i, hi'⟩ (hMatch.2.2.1 ⟨i, hi'⟩)
    by_cases hDecl : aig.decls[(lhs.get i hi').gate]'(lhs.get i hi').hgate = .false
    · simp only [Bool.false_eq_true, ite_false, h.mpr hDecl, ite_true, nativeKnownTerm, dite_eq_left hi', hDecl]
    · simp only [Bool.false_eq_true, ite_false, mt h.mp hDecl, nativeKnownTerm, dite_eq_left hi', hDecl]
  · rw [UniformBitblast.countKnown, hMatch.1, countKnown_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := hKnown rhs (UniformVectorTable.right q i) ⟨i, hi'⟩ (hMatch.2.2.2 ⟨i, hi'⟩)
    by_cases hDecl : aig.decls[(rhs.get i hi').gate]'(rhs.get i hi').hgate = .false
    · simp only [ite_true, h.mpr hDecl, nativeKnownTerm, dite_eq_left hi', hDecl]
    · simp only [ite_true, mt h.mp hDecl, ite_false, nativeKnownTerm, dite_eq_left hi', hDecl]

/-- Exact general request-constructor equation; no fitted-field premise is
needed because both sides use the same literal clipped table encoding. -/
theorem produceRequest_eq (g : Word → Word) (w c l r : Word → ℕ) (z : Word) :
    UniformVectorTable.produceRequest g w c l r z = UniformVectorTable.request (g z) (w z) (c z)
      ((List.range (w z)).map fun i => l (pair z (List.replicate i true)))
      ((List.range (w z)).map fun i => r (pair z (List.replicate i true))) := by
  rw [UniformVectorTable.produceRequest, UniformVectorTable.request, UniformNatTable.produce_eq]
  apply congrArg (fun fields => pair (g z) (UniformNatTable.encode (width (g z)) fields))
  let lhs := (List.range (w z)).map fun i => l (pair z (List.replicate i true))
  let rhs := (List.range (w z)).map fun i => r (pair z (List.replicate i true))
  have hL : lhs.length = w z := by simp [lhs]
  have hR : rhs.length = w z := by simp [rhs]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_append]
    simp <;> omega
  · intro i hi hTarget
    rw [← List.getD_eq_getElem _ 0 hTarget]
    simp only [List.getElem_map, List.getElem_range, pairFst_pair, pairSnd_pair, List.length_replicate]
    have hi' : i < 2 + 2 * w z := by simpa only [List.length_map, List.length_range] using hi
    by_cases h0 : i = 0
    · subst i
      rfl
    by_cases h1 : i = 1
    · subst i
      rfl
    simp only [h0, h1, ite_false, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (show [w z, c z].length ≤ i by simp; omega)]
    change (if i < 2 + w z then l _ else r _) = (lhs ++ rhs).getD (i - 2) 0
    by_cases hLeft : i < 2 + w z
    · have hli : i - 2 < lhs.length := by omega
      rw [ite_eq_left hLeft, List.getD_append _ _ _ _ hli, List.getD_eq_getElem _ _ hli]
      simp [lhs]
    · have hli : lhs.length ≤ i - 2 := by omega
      have hri : i - 2 - lhs.length < rhs.length := by omega
      rw [ite_eq_right hLeft, List.getD_append_right _ _ _ _ hli, List.getD_eq_getElem _ _ hri]
      simp [rhs, hL]

/-- Literal request agreement after Std's exact known-count swap test. -/
theorem orderedRequest_native (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 3 * U + 10) ≤ W) :
    UniformBitblast.orderedRequest (UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs) =
      if AIG.RefVec.countKnown aig lhs < AIG.RefVec.countKnown aig rhs then
        UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
      else UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) rhs lhs := by
  let c := aig.mkConstCached false
  let q := UniformBitblastMapCorrectness.request W aig c lhs rhs
  have hMatch := initial_matches aig c lhs rhs hRoom
  have hCounts : UniformBitblast.countKnown false q = AIG.RefVec.countKnown aig lhs ∧
      UniformBitblast.countKnown true q = AIG.RefVec.countKnown aig rhs :=
    countKnown_request aig c lhs rhs hRoom
  have hWidth : UniformVectorTable.requestWidth q = U := hMatch.1
  have hGraph : pairFst q = UniformAIG.encode W aig := by
    simp only [q, UniformBitblastMapCorrectness.request, UniformVectorTable.request, pairFst_pair]
  have hLeft : (List.range U).map (UniformVectorTable.left q) = vectorAddresses lhs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < U := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      rw [← List.getD_eq_getElem _ 0 hj]
      exact (hMatch.2.2.1 ⟨i, hi'⟩).trans (vectorAddresses_get lhs ⟨i, hi'⟩).symm
  have hRight : (List.range U).map (UniformVectorTable.right q) = vectorAddresses rhs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < U := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      rw [← List.getD_eq_getElem _ 0 hj]
      exact (hMatch.2.2.2 ⟨i, hi'⟩).trans (vectorAddresses_get rhs ⟨i, hi'⟩).symm
  have hC : (writeRef c).val = 0 := by
    simp [c, AIG.mkConstCached, writeRef, fanin_mk_value]
  change UniformBitblast.orderedRequest q = if _ then q else UniformBitblastMapCorrectness.request W aig c rhs lhs
  rw [UniformBitblast.orderedRequest, produceRequest_eq, hWidth, hGraph]
  by_cases hKeep : AIG.RefVec.countKnown aig lhs < AIG.RefVec.countKnown aig rhs
  · simp only [pairFst_pair, pairSnd_pair, List.length_replicate, hCounts.1, hCounts.2,
      hKeep, ite_true]
    rw [hLeft, hRight]
    simp only [q, UniformBitblastMapCorrectness.request, hC]
  · simp only [pairFst_pair, pairSnd_pair, List.length_replicate, hCounts.1, hCounts.2,
      hKeep, ite_false]
    rw [hLeft, hRight]
    simp only [UniformBitblastMapCorrectness.request, hC]

/-- Swapping the two fitted operand blocks preserves the literal input
length, allowing the same original protected cap to be used by addition. -/
theorem orderedRequest_length (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 3 * U + 10) ≤ W) :
    (UniformBitblast.orderedRequest (UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs)).length =
      (UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs).length := by
  rw [orderedRequest_native aig lhs rhs hRoom]
  split <;> simp [UniformBitblastMapCorrectness.request, UniformVectorTable.request,
    UniformNatTable.encode, pair_length, List.length_flatMap, UniformNatTable.field_length]

end FairDivision.Optimization.UniformBitblastKnownOrder
