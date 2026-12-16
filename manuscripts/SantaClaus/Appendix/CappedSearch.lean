import SantaClaus.Appendix.GridSearch
import Algorithms.SC.WordOps
import SantaClaus.Algorithm.Solver

/-! A bounded LP oracle for the exact threshold search. -/
noncomputable section
namespace SantaClaus

namespace Capped
open Complexity FairDivision.Optimization
open UniformLaxProgramFP RationalWordOpsFP
open scoped Classical

def negativeCap (x y : Word) := rationalFields (ratOp .sub (ratBits 0) (ratMin x y))

def cappedWriter : LPWriter where
  rows := dimensionRows
  cols := dimensionCols
  A := writeA (rat 0) (rat 1) negativeCap
  b := writeB (rat 0) (rat 1) rationalFields
  c := writeC (rat 0) (rat 1)
  rows_fp := dimensionRows_fp
  cols_fp := dimensionCols_fp
  A_fp := by
    apply writeA_fp
    intro x y hx hy
    have h := ratOp_fp .sub (constFn_mem_FP (ratBits 0)) (ratMin_fp hx hy)
    have hc := mem_FP_comp h rationalFields_fp
    exact hc
  b_fp := writeB_fp _ _ rationalFields_fp
  c_fp := writeC_fp _ _

def trial (z : Word) : Bool := decide (RationalWordOrderFP.le (rationalFields (fieldAt z 1))
  (cappedWriter.coord (fun _ => 0) z))

def cellIndex (w : Word) :=
  (pairSnd w).length + goodsField (pairFst (pairFst w)) * (pairSnd (pairFst w)).length + 1

def fetchCell (w : Word) : Word :=
  recoverRat (OptimalPrimalWordFP.read cellIndex
    (fun u => cappedWriter.reply (pairFst (pairFst u))) w)

def fetchRow : Word → Word :=
  emit (fun u => goodsField (pairFst u)) (fun w => frame (fetchCell w))

def fetchTable : Word → Word :=
  emit agentsField (fun u => frame (fetchRow u))

theorem trial_fp : FPPred (fun w => trial w = true) := by
  have hv := mem_FP_comp (fieldAt_fp id_mem_FP (UnaryFn.const 1)) rationalFields_fp
  have ht := cappedWriter.test_fp (UnaryFn.const 0) hv
  exact ht.of_iff (fun _ => decide_eq_true_iff.symm)

theorem fetchTable_fp : fetchTable ∈ FP := by
  have h := Cobham.fstBlock_mem_FP
  have hh := mem_FP_comp h h
  have hm := field_dimensions_fp.2
  have hi : UnaryFn cellIndex :=
    (UnaryFn.index.add ((hm.comp hh).mul (UnaryFn.index.comp h))).add (UnaryFn.const 1)
  have hread := OptimalPrimalWordFP.read_fp hi (mem_FP_comp hh cappedWriter.reply_fp)
  have hcell := mem_FP_comp hread recoverRat_fp
  have hrow := emit_fp (hm.comp h) (frame_fp hcell)
  have ht := emit_fp field_dimensions_fp.1 (frame_fp hrow)
  exact ht

set_option maxHeartbeats 1500000 in
theorem oracle_correct (I : Inst) (T : ℚ) (hn : 0 ≤ T) :
    (trial (queryWord I T) = true ↔ feasible I T) ∧
    (feasible I T → ∃ x : SharesSC I, fetchTable (queryWord I T) = sharesBits I x ∧
      fractionalSC I x ∧ ∀ i, T ≤ ∑ g, x i g * min T (I.v i g)) := by
  have hneg (t v : ℚ) : negativeCap (ratBits t) (ratBits v) = rat (-min t v) := by
    rw [negativeCap, ratMin_exact, ratOp_exact, rationalFields_ratBits]
    simp [RationalWordOpsFP.Op.eval]
  have hrep : cappedWriter.Represents (queryWord I T) (program I T) := by
    dsimp only [LPWriter.Represents, cappedWriter, child]
    exact writer_spec I T rat rationalFields negativeCap rationalFields_ratBits hneg
  obtain ⟨hf, hb⟩ := valid_input I T hn
  obtain ⟨x, _, hx, hcoord⟩ := cappedWriter.primal_optimal_rat hrep hf hb
  obtain ⟨_, htop, hfrac, hutil⟩ := (constraints I T x).mp hx.1
  obtain ⟨hn', hm, ht, _⟩ := access I T
  have he := reaches_iff I T hn x hx
  constructor
  · rw [trial, decide_eq_true_iff, ht, rationalFields_ratBits, hcoord (fun _ => 0) 0 rfl,
      RationalWordOrderFP.le_exact, ← he]
    exact ⟨le_antisymm htop, fun h => h.ge⟩
  · intro h
    rw [he.mpr h] at hutil
    refine ⟨readShares I x, ?_, hfrac, hutil⟩
    refine emit_frames agentsField fetchRow (queryWord I T)
      (fun i => tab (fun g => ratBits (readShares I x i g))) hn' ?_
    intro i
    refine emit_frames (fun u => goodsField (pairFst u)) fetchCell _ _ ?_ ?_
    · simp [child, hm]
    intro g
    let u := child (child (queryWord I T) i) g
    have hi : cellIndex u = (cell I i g).val := by
      simp only [cellIndex, u, child, pairFst_pair, pairSnd_pair, List.length_replicate, hm]
      rfl
    have h := hcoord (fun _ => cellIndex u) (cell I i g) hi
    have hw : fetchCell u = recoverRat (cappedWriter.coord (fun _ => cellIndex u)
        (queryWord I T)) := by
      unfold fetchCell LPWriter.coord OptimalPrimalWordFP.read RationalWordInputsFP.readAt
      simp only [u, child, pairFst_pair]
    change fetchCell u = ratBits (readShares I x i g)
    rw [hw, h, recoverRat_rat]
    rfl

end Capped

/-- Integer-grid search on the capped LP. Zero is allowed for zero optimum. -/
-- uses:
theorem cappedSearch :
    Poly encode (fun I w => ∃ (T : ℚ) (x : SharesSC I),
      w = pack [ratBits T, sharesBits I x] ∧ opt I ≤ T ∧ 0 ≤ T ∧ fractionalSC I x ∧
      ∀ i, T ≤ ∑ g, x i g * min T (I.v i g)) := by
  refine Capped.search_from_oracle (add := ratOp .add) (mul := ratOp .mul)
    (fun hx hy => ratOp_fp .add hx hy) ?_
    (fun hx hy => ratOp_fp .mul hx hy) ?_
    Capped.trial Capped.trial_fp Capped.fetchTable Capped.fetchTable_fp Capped.oracle_correct
  · exact ratOp_exact .add
  · exact ratOp_exact .mul

end SantaClaus
