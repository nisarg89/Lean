import SantaClaus.Hardness.UtilityInput
import SantaClaus.Hardness.RoundedRead
import SantaClaus.Algorithm.ExchangeNumbers

/-! The padded table input and the exact rational tests for both exceptional cases. -/
noncomputable section
namespace SantaClaus.PromiseTest
open Complexity FairDivision.Optimization UniformLaxProgramFP Capped SlotWords
open scoped Classical

def record (w : Word) := pack [instanceWord w,ratBits 0]

abbrev board (w : Word) : Board :=
  let m := goodsField (record w)
  ⟨agentsField (record w),m,accuracy w,(frameRest w).length,
    fun i g => readUnits (gridWidth m (accuracy w)) (valueField (record w) i g)⟩

def first (w : Word) :=
  emit (fun z => (board z).goods) (fun _ => frame (natBits 1)) w

def divisor (w : Word) := denom (board w).agents (max 1 (accuracy w))

theorem record_fp : record ∈ FP := by
  exact pairPack_fp fields_fp.1 (constFn_mem_FP (ratBits 0))

set_option maxHeartbeats 2200000 in
theorem board_fp : Efficient board := by
  have hn := field_dimensions_fp.1.comp record_fp
  have hm := field_dimensions_fp.2.comp record_fp
  have hd := ((UnaryFn.const 2).mul fields_fp.2.1).mul ((UnaryFn.const 1).max hm)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [board]; exact hn
  · simp only [board]; exact hm
  · simp only [board]; exact fields_fp.2.1
  · simp only [board]; exact UnaryFn.length frameRest_fp
  intro z i j hz hi hj
  simp only [board]
  exact readUnits_fp (hd.comp hz) (fieldAt_fp (fieldAt_fp (fieldAt_fp (fieldAt_fp
    (mem_FP_comp hz record_fp) (UnaryFn.const 0)) (UnaryFn.const 2)) hi) hj)

theorem first_fp : first ∈ FP := by
  unfold first
  exact emit_fp board_fp.m (constFn_mem_FP (frame (natBits 1)))

theorem divisor_fp : UnaryFn divisor := by
  have hr := unary_ceil_root (board_fp.n.add (UnaryFn.const 1))
    ((UnaryFn.const 1).max fields_fp.2.1) (fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  exact hr.sub (UnaryFn.const 1)

set_option maxHeartbeats 2200000 in
theorem board_exact (C : ℕ) (x : PromiseInput) :
    (board (padded C x)).agents = x.1.n ∧ (board (padded C x)).goods = x.1.m ∧
      first (padded C x) = out x.1 (allToFirst x.1) ∧
      divisor (padded C x) = denom x.1.n (promiseParam x) := by
  obtain ⟨hi,hb,_,_⟩ := fields C x
  have hr : record (padded C x) = queryWord x.1 0 := by rw [record,hi]; rfl
  obtain ⟨hn,hm,_,_⟩ := access x.1 0
  have hn' : (board (padded C x)).agents = x.1.n := by
    change agentsField (record (padded C x)) = _
    rw [hr,hn]
  have hm' : (board (padded C x)).goods = x.1.m := by
    change goodsField (record (padded C x)) = _
    rw [hr,hm]
  refine ⟨hn',hm',?_,?_⟩
  · exact emit_frames (fun z => (board z).goods) (fun _ => natBits 1) (padded C x)
      (fun _ : Fin x.1.m => natBits 1) hm' (fun _ => rfl)
  · rw [divisor,hn',hb,max_eq_right (show 1 ≤ promiseParam x from x.2.property)]

set_option maxHeartbeats 2200000 in
theorem board_fits (C : ℕ) (x : PromiseInput) (h : x.1.n < cutoff C (promiseParam x)) :
    (board (padded C x)).Fits x.1 (promiseParam x) := by
  obtain ⟨hi,hb,_,hw⟩ := fields C x
  obtain ⟨hn,hm,_,_⟩ := board_exact C x
  have hr : record (padded C x) = queryWord x.1 0 := by rw [record,hi]; rfl
  refine ⟨hn,hm,?_,?_,?_⟩
  · simp only [board]
    exact hb
  · simp only [board]
    rw [hw]
    exact (padding_bounds C x).1 h
  · intro i g
    simp only [board]
    rw [hb,hr,(access x.1 0).2.1,(access x.1 0).2.2.2 i g]
    exact readUnits_exact _ (x.1.nonneg i g)

end SantaClaus.PromiseTest
