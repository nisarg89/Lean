import SantaClaus.Gap.WireRoute
import SantaClaus.Gap.RankOps
import Algorithms.SC.Unary

/-! Polynomial-time access to wire ranks and to both endpoint slots. -/
noncomputable section
namespace SantaClaus.ListData.Computable
open Complexity

variable {r : Word → ListData} (h : ListData.Computable r)
variable {z : Word → Word} {i j a : Word → ℕ}

include h

theorem q_fp : UnaryFn (fun w => (r w).q) := by
  exact ((unary_sqrt (h.lists.sub (UnaryFn.const 1))).add (UnaryFn.const 1)).pow_const 2

theorem block_fp : UnaryFn (fun w => (r w).blockSize) := by
  exact ((((UnaryFn.const 4).mul h.budget).add h.q_fp).sub (UnaryFn.const 1)).div h.q_fp

theorem before_fp (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) (ha : UnaryFn a) :
    UnaryFn (fun w => (r (z w)).before (i w) (j w) (a w)) := by
  have h₁ := h.otherList (mem_FP_comp Cobham.fstBlock_mem_FP hz) hi.lift UnaryFn.index
  apply (ha.count (FPPred.eq h₁ hj.lift)).of_eq
  intro w
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,before]

theorem offset_fp (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun w => (r (z w)).offset (i w) (j w)) := by
  have hz' := mem_FP_comp Cobham.fstBlock_mem_FP hz
  have hb := h.before_fp hz' hi.lift UnaryFn.index (h.width hz' hi.lift)
  exact QueryNetwork.Index.sum_fp (a := fun w t =>
    (r (z w)).before (i w) t ((r (z w)).width (i w)) / (r (z w)).q + 1)
    hj ((hb.div (h.q_fp.comp hz')).add (UnaryFn.const 1))

theorem rank_fp (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) :
    UnaryFn (fun w => (r (z w)).wireRank (i w) (a w)) := by
  have hj := h.otherList hz hi ha
  exact UnaryFn.ite (FPPred.lt hi hj) (h.before_fp hz hi hj ha)
    (h.before_fp hz hj hi (h.otherPort hz hi ha))

theorem aux_fp (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) :
    UnaryFn (fun w => (r (z w)).aux (i w) (a w)) := by
  exact (h.rank_fp hz hi ha).mod (h.q_fp.comp hz)

theorem slot_fp (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) :
    UnaryFn (fun w => (r (z w)).slot (i w) (a w)) := by
  exact (h.offset_fp hz hi (h.otherList hz hi ha)).add
    ((h.rank_fp hz hi ha).div (h.q_fp.comp hz))

end SantaClaus.ListData.Computable
