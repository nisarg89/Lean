import SantaClaus.Gap.WireMatch
import SantaClaus.Gap.WireRouteFP

/-! Fixed-cost field tests and bounded searches for the active incidences. -/
noncomputable section
namespace SantaClaus.ListData.Computable
open Complexity

variable {r : Word → ListData} (h : ListData.Computable r)
variable {z : Word → Word} {i j a s k : Word → ℕ}

private theorem test_fp (hk : UnaryFn k) (ha : UnaryFn a) :
    FPPred (fun w => (k w).testBit (a w) = true) := by
  apply (FPPred.getBit (bits_mem_FP hk) ha).of_iff
  intro w
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

include h

theorem address_fp (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) :
    UnaryFn (fun w => (r (z w)).address (i w) (a w)) := by
  exact (hi.mul (h.block_fp.comp hz)).add (h.slot_fp hz hi ha)

theorem key_fp (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a) :
    UnaryFn (fun w => (r (z w)).key (i w) (a w)) := by
  exact (h.address_fp hz hi ha).min
    (h.address_fp hz (h.otherList hz hi ha) (h.otherPort hz hi ha))

private theorem mark_fp (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) (hs : UnaryFn s)
    (P : Word → ℕ → Prop) (hp : FPPred (fun w => P (pairFst w) (pairSnd w).length)) :
    FPPred (fun w => (r (z w)).mark (i w) (j w) (s w) (P w)) := by
  have hz' := mem_FP_comp Cobham.fstBlock_mem_FP hz
  have ha := FPPred.eq (h.aux_fp hz' hi.lift UnaryFn.index) hj.lift
  have hb := FPPred.eq (h.slot_fp hz' hi.lift UnaryFn.index) hs.lift
  have hm := FPPred.exists_lt (h.width hz hi) (ha.and (hb.and hp))
  apply ((FPPred.lt hi (h.lists.comp hz)).and hm).of_iff
  intro w
  simp only [Function.comp_apply,mark,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem source_fp (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) (hs : UnaryFn s)
    (hk : UnaryFn k) :
    FPPred (fun w => (r (z w)).sourceMark (i w) (j w) (s w) (k w)) := by
  exact h.mark_fp hz hi hj hs (fun w a => (r (z w)).bit (i w) (k w) a = true)
    (h.bit (mem_FP_comp Cobham.fstBlock_mem_FP hz) hi.lift hk.lift UnaryFn.index)

theorem copy_fp (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) (hs : UnaryFn s)
    (hk : UnaryFn k) :
    FPPred (fun w => (r (z w)).copyMark (i w) (j w) (s w) (k w)) := by
  exact h.mark_fp hz hi hj hs
    (fun w a => (k w).testBit ((r (z w)).key (i w) a) = true)
    (test_fp hk.lift (h.key_fp (mem_FP_comp Cobham.fstBlock_mem_FP hz) hi.lift UnaryFn.index))

end SantaClaus.ListData.Computable
