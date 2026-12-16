import SantaClaus.Gap.MatrixPlanFP
import SantaClaus.Gap.RawPlan

/-! Read the uniform seed coordinates through the mixed-radix numbering
and evaluate the encoded query entries from the unary field tables. -/
noncomputable section
namespace SantaClaus.MatrixPlan.Computable
open Complexity QueryNetwork FFE

variable {A : Word → MatrixPlan} {c : Word → CodeData} {cap : Word → ℕ} {e : Alphabet}
    (h : Computable e A) (hc : CodeData.Computable e c) (hb : UnaryFn cap)
    (u : CodeFieldˣ ≃ Fin 16383)
    {z : Word → Word} {i a g t j k l d : Word → ℕ}

include h

private theorem padded_fp (hz : z ∈ FP) (hj : UnaryFn j) (b : CodeField)
    (f : Word → ℕ → CodeField) (hf : ScalarFP e (fun w => f w (j w-1))) :
    ScalarFP e (fun w => (A (z w)).padded b (j w) (f w)) := by
  exact ScalarFP.ite (FPPred.eq hj (UnaryFn.const 0)) (ScalarFP.const e b)
    (ScalarFP.ite (FPPred.lt hj ((h.localSize.comp hz).add (UnaryFn.const 1)))
      hf (ScalarFP.const e 0))

include hc in
private theorem local_fp (hz : z ∈ FP) (hi : UnaryFn i) (ha : UnaryFn a)
    (ht : UnaryFn t) (hj : UnaryFn j) (hl : UnaryFn l) :
    ScalarFP e (fun w => (A (z w)).localEntry (c (z w)) (i w) (a w) (t w) (j w) (l w)) := by
  apply padded_fp h hz hj 0 (fun w x => (A (z w)).padded 0 (l w) fun y =>
    (c (z w)).encode ((A (z w)).cell (i w) (a w)
      ((A (z w)).row (i w) x) ((A (z w)).col (i w) y)) (t w))
  apply padded_fp h hz hl 0 (fun w y => (c (z w)).encode ((A (z w)).cell (i w) (a w)
    ((A (z w)).row (i w) (j w-1)) ((A (z w)).col (i w) y)) (t w))
  have hx := h.row hz hi (hj.sub (UnaryFn.const 1))
  have hy := h.col hz hi (hl.sub (UnaryFn.const 1))
  exact hc.encode_fp (f := fun w => (A (z w)).cell (i w) (a w)
    ((A (z w)).row (i w) (j w-1)) ((A (z w)).col (i w) (l w-1))) hz ht
    (h.cell (mem_FP_comp Cobham.fstBlock_mem_FP hz) hi.lift ha.lift hx.lift hy.lift UnaryFn.index)

include hc hb

private theorem coeff_fp (side : ℕ) (hz : z ∈ FP) (hd : UnaryFn d) (hg : UnaryFn g)
    (hk : UnaryFn k) :
    ScalarFP e (fun w => (A (z w)).readCoeff (c (z w)) (cap (z w)) e u (d w)
      side (g w) (k w)) := by
  have hs : RawFields.ShapeFP (fun w => (A w).sizesOnly (c w) (cap w)) :=
    ⟨h.stages,h.localSize.add (UnaryFn.const 2),hc.length,hb⟩
  have hw := hs.width.comp hz
  have hx := Index.readDigit_fp (hb.comp hz) (hs.bases_fp hz).2.2.2.1 hd (hg.div hw)
  exact hs.seed_fp hz e hx hk (UnaryFn.const (u 1).val) (UnaryFn.const side) (hg.mod hw)

private theorem query_fp (axis : Word → ℕ → ℕ → ℕ) (ha : AxisFP axis) (side : ℕ)
    (first : CodeField) (hz : z ∈ FP) (hd : UnaryFn d) (hi : UnaryFn i)
    (ht : UnaryFn t) (hj : UnaryFn j) :
    ScalarFP e (fun w => (A (z w)).queryEntry (c (z w)) (cap (z w)) e u
      (axis (z w)) side first (d w) (i w) (t w) (j w)) := by
  apply padded_fp h hz hj first (fun w y => (c (z w)).encode
    ((A (z w)).readCoeff (c (z w)) (cap (z w)) e u (d w) side (axis (z w) (i w) y)) (t w))
  have hg := ha hz hi (hj.sub (UnaryFn.const 1))
  exact hc.encode_fp (f := fun w => (A (z w)).readCoeff (c (z w)) (cap (z w)) e u
    (d w) side (axis (z w) (i w) (j w-1))) hz ht
    (coeff_fp h hc hb u side (mem_FP_comp Cobham.fstBlock_mem_FP hz)
      hd.lift hg.lift UnaryFn.index)

set_option maxHeartbeats 800000 in
theorem raw_fp :
    RawFields.Computable e (fun w => (A w).raw (c w) (cap w) e u) := by
  refine ⟨h.stages,h.localSize.add (UnaryFn.const 2),hc.length,hc.rightRows,hb,h.count,
    ?_,?_,?_,hc.right⟩
  · intro z i a t j l hz hi ha ht hj hl
    exact local_fp h hc hz hi ha ht hj hl
  · intro z d i t j hz hd hi ht hj
    have h₁ := query_fp h hc hb u (fun w => (A w).row) h.row 0 0 hz hd hi ht hj
    exact h₁
  · intro z d i t j hz hd hi ht hj
    have h₂ := query_fp h hc hb u (fun w => (A w).col) h.col 1 1 hz hd hi ht hj
    exact h₂

end SantaClaus.MatrixPlan.Computable
