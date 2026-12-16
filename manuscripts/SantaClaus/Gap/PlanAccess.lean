import SantaClaus.Gap.MatrixPlanFP
import SantaClaus.Gap.EqualityPlan
import SantaClaus.Gap.XorPlan
import SantaClaus.Gap.WireMatchFP

/-! Bounded digit arithmetic for the common plans. -/
noncomputable section
namespace SantaClaus.ListData.Computable
open Complexity FFE GridBlock
open scoped Classical

variable (e : Alphabet) {r : Word → ListData} (h : ListData.Computable r)
  {k cap z i j x y a s t : Word → ℕ}

private theorem pair_fp (hz : UnaryFn z) (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun w => GridBlock.pair (z w) (i w) (j w)) := by
  exact hj.add (hz.mul hi)

private theorem axis_fp (hz : UnaryFn z) (f : Word → ℕ → ℕ)
    (hf : ∀ {g : Word → Word} {n : Word → ℕ}, g ∈ FP → UnaryFn n →
        UnaryFn (fun w => f (g w) (n w))) :
    MatrixPlan.AxisFP (fun w => axis (z w) (f w)) := by
  intro g i j hg hi hj
  have hw := hz.comp hg
  have hq := hw.pow_const 2
  have hb := hj.mod hw
  have hd := hj.div hw
  exact UnaryFn.ite (FPPred.lt hi hq)
    (pair_fp hw (pair_fp hw (hf hg hi) hd) hb)
    (pair_fp hw (pair_fp hw hd (hf hg (hi.sub hq))) hb)

include h

private theorem packed_fp (b : Bool) {g : Word → Word} (hg : g ∈ FP)
    (hi : UnaryFn i) (hj : UnaryFn j) (hs : UnaryFn s) (ha : UnaryFn a) :
    ScalarFP e (fun w => (r (g w)).packed (i w) (j w) (s w) (a w) b) := by
  have hs' := FPPred.lt hs (h.block_fp.comp hg)
  have hu := hs'.and (h.source_fp hg hi hj hs ha)
  have hv := hs'.and (h.copy_fp hg hi hj hs ha)
  have wt {P : Word → Prop} (hp : FPPred P) : ScalarFP e (fun w => weight (P w)) :=
    ScalarFP.ite hp (ScalarFP.const e 1) (ScalarFP.const e 0)
  cases b
  · exact wt hv
  · exact wt hu

theorem equalityPlan_fp (hk : UnaryFn k) (hc : UnaryFn cap) :
    MatrixPlan.Computable e (fun w => (r w).equalityPlan (k w) (cap w)) := by
  have hw : UnaryFn (fun w => padWidth (r w).K) :=
    (unary_sqrt (h.lists.sub (UnaryFn.const 1))).add (UnaryFn.const 1)
  have hb := (UnaryFn.const 2).powMin (h.q_fp.mul h.block_fp) hc
  refine ⟨(UnaryFn.const 2).mul h.q_fp,h.q_fp,?_,?_,?_,?_⟩
  · intro g i hg hi
    exact UnaryFn.ite (FPPred.lt hi (h.lists.comp hg)) (h.count hg hi)
      (UnaryFn.ite (FPPred.lt hi (h.q_fp.comp hg)) (UnaryFn.const 1) (hb.comp hg))
  · exact axis_fp hw (fun w i => i / padWidth (r w).K)
      (fun hg hi => hi.div (hw.comp hg))
  · exact axis_fp hw (fun w i => i % padWidth (r w).K)
      (fun hg hi => hi.mod (hw.comp hg))
  · intro g i a x y t hg hi ha hx hy ht
    have hw' := hw.comp hg
    have ho := pair_fp hw' ((hx.div hw').div hw') ((hy.div hw').div hw')
    have hr := pair_fp hw' ((hx.div hw').mod hw') ((hy.div hw').mod hw')
    have hs := pair_fp (hk.comp hg) (pair_fp hw' (hx.mod hw') (hy.mod hw')) ht
    have h₁ := ScalarFP.ite (FPPred.eq hi ho) (h.packed_fp e true hg ho hr hs ha)
      (ScalarFP.const e 0)
    have h₂ := ScalarFP.ite (FPPred.eq hi ((h.q_fp.comp hg).add hr))
      (h.packed_fp e false hg ho hr hs ha) (ScalarFP.const e 0)
    exact ScalarFP.binary (· + ·) h₁ h₂

theorem xorPlan_fp (hk : UnaryFn k) :
    MatrixPlan.Computable e (fun w => (r w).xorPlan (k w)) := by
  have hd := h.lists.pow_const 2
  refine ⟨h.lists,hd,h.count,fun _ _ hj => hj,fun _ _ hj => hj,?_⟩
  intro g i a x y t hg hi ha hx hy ht
  have hn := pair_fp (hk.comp hg) (pair_fp (hd.comp hg) hx hy) ht
  have hb := (FPPred.lt hn (h.width hg hi)).and (h.bit hg hi ha hn)
  have hu := ScalarFP.ite hb (ScalarFP.const e 1) (ScalarFP.const e 0)
  unfold ScalarFP at hu ⊢
  apply hu.of_eq
  intro w
  let n := GridBlock.pair (k (g w)) (GridBlock.pair ((r (g w)).K^2) (x w) (y w)) (t w)
  change (e (if n < (r (g w)).width (i w) ∧ (r (g w)).bit (i w) (a w) n = true then
    1 else 0)).val = (e ((r (g w)).xorEntry (i w) (a w) n : CodeField)).val
  by_cases hw : n < (r (g w)).width (i w)
  · cases hh : (r (g w)).bit (i w) (a w) n <;> simp [hw,xorEntry,hh]
  · simp [hw,xorEntry]

end SantaClaus.ListData.Computable
