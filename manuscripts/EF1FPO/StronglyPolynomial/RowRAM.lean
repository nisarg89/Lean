import EF1FPO.StronglyPolynomial.RowRAMSpec

/-! The fixed-access numerator/denominator row kernel, independent of perturbation. -/

namespace EF1FPO.V5RowRAM

open OAI.Optimization.LinearProgramming.RAM
open Block.Eval
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P : K → Prop} {s n : ℕ} {m : Memory K}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem cell_succ (b j : ℕ) : cell s m b (j+1) = cell s m b j + s := by
  simp [cell, Nat.mul_succ, Nat.add_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem product_succ (j : ℕ) :
    product s m (j+1) = product s m j * den s m j := Finset.prod_range_succ _ _

private theorem advance_correct (p s : ℕ) (m : Memory K) (h : m.AllData P) :
    Block.Eval (Memory.AllData P) (advance p s) m s (m.putIndex p (m.index p + s)) := by
  induction s generalizing m with
  | zero =>
      have he : m.putIndex p (m.index p + 0) = m := by
        cases m
        simp [Memory.putIndex, Function.update_eq_self]
      rw [he]
      exact .skip h
  | succ s ih =>
      let u := m.putIndex p (m.index p + 1)
      have eu := op_incr m p p h (h.putIndex p _)
      have ev := ih u (h.putIndex p _)
      have he : u.putIndex p (u.index p + s) = m.putIndex p (m.index p + (s+1)) := by
        simp [u, Memory.putIndex, Function.update_idem, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm]
      rw [he] at ev
      simpa only [advance, List.replicate_succ, Block.straight, Nat.one_add] using eu.seq ev

private theorem product_correct (layout : Layout s m n) (h : ScalarSafety P s m n) :
    ∃ t, Block.Eval (Memory.AllData P) (productPass s) m (productCost s n) t ∧
      ProductAt P s m n t := by
  have p1 : P (1 : K) := by simpa [product] using h.prefix_safe 0 (Nat.zero_le n)
  let a := m.putData 0 1
  let b := a.putIndex 1 (a.index 6)
  have ha : a.AllData P := h.initial.putData 0 p1
  have hb : b.AllData P := ha.putIndex 1 _
  have e₁ : Block.Eval (Memory.AllData P) (.op (.const 0 1)) m 1 a := by
    simpa [a] using op_const m 0 1 h.initial (by simpa using ha)
  have e₂ : Block.Eval (Memory.AllData P) (.op (.addrCopy 1 6)) a 1 b :=
    op_addrCopy a 1 6 ha hb
  have init : ProductAt P s m 0 (b.putIndex 0 0) := by
    refine ⟨hb.putIndex 0 0, by simp, by simp [b, a, cell], by simp [b, a, product], ?_, ?_⟩
    · intro r hr
      simp [b, a, hr.1]
    · intro r hr
      simp [b, a, Memory.putIndex, Function.update_of_ne (by omega : r ≠ 0), Function.update_of_ne (by omega : r ≠ 1)]
  obtain ⟨t, ev, ht⟩ := forRange_invariant_exact (safe := Memory.AllData P)
    (body := productBody s) 0 4 n (1+(1+s)) (ProductAt P s m) b hb init
    (fun j u hu => ⟨hu.safe, hu.count, (hu.index_frame 4 le_rfl).trans layout.length⟩) (by
      intro j hj u hu
      have hd : u.data (u.index 1) = den s m j := by
        rw [hu.den_ptr]
        exact hu.frame _ (layout.den_scratch j hj)
      let x := u.putData 2 (den s m j)
      have hx : x.AllData P := hu.safe.putData 2 (h.initial _)
      have loadRun : Block.Eval (Memory.AllData P) (.op (.load 2 1)) u 1 x := by
        simpa only [hd] using op_load u 2 1 hu.safe (show (u.putData 2 (u.data (u.index 1))).AllData P by rw [hd]; exact hx)
      have hm : x.data 0 * x.data 2 = product s m (j+1) := by
        simp [x, hu.product_eq, product_succ]
      let y := x.putData 0 (product s m (j+1))
      have hy : y.AllData P := hx.putData 0 (h.prefix_safe _ (Nat.succ_le_of_lt hj))
      have mulRun : Block.Eval (Memory.AllData P) (.op (.mul 0 0 2)) x 1 y := by
        simpa only [hm] using op_mul x 0 0 2 hx (show (x.putData 0 (x.data 0*x.data 2)).AllData P by rw [hm]; exact hy)
      let z := y.putIndex 1 (y.index 1 + s)
      refine ⟨z, loadRun.seq (mulRun.seq (advance_correct 1 s y hy)), ?_⟩
      refine ⟨hy.putIndex 1 _ |>.putIndex 0 _, ?_, ?_, ?_, ?_, ?_⟩
      · simp [z, y, x, hu.count]
      · simpa [z, y, x, hu.den_ptr] using (cell_succ (s := s) (m := m) 6 j).symm
      · simp [z, y]
      · intro r hr
        simp [z, y, x, hr.1, hr.2.1, hu.frame _ hr]
      · intro r hr
        simp [z, y, x, Memory.putIndex, Function.update_of_ne (by omega : r ≠ 0), Function.update_of_ne (by omega : r ≠ 1), hu.index_frame _ hr])
  exact ⟨t, e₁.seq (e₂.seq ev), ht⟩

private theorem scale_correct {u : Memory K} (layout : Layout s m n) (h : ScalarSafety P s m n)
    (hu : ProductAt P s m n u) :
    ∃ t, Block.Eval (Memory.AllData P) (scalePass s) u (scaleCost s n) t ∧
      ScaleAt P s m n n t := by
  let a := u.putIndex 1 (u.index 6)
  let b := a.putIndex 2 (a.index 5)
  let c := b.putIndex 3 (b.index 7)
  have ha : a.AllData P := hu.safe.putIndex 1 _
  have hb : b.AllData P := ha.putIndex 2 _
  have hc : c.AllData P := hb.putIndex 3 _
  have e₁ := op_addrCopy u 1 6 hu.safe ha
  have e₂ := op_addrCopy a 2 5 ha hb
  have e₃ := op_addrCopy b 3 7 hb hc
  have init : ScaleAt P s m n 0 (c.putIndex 0 0) := by
    refine ⟨hc.putIndex 0 0, by simp, ?_, ?_, ?_, hu.product_eq,
      fun _ hl => (Nat.not_lt_zero _ hl).elim, fun r hr _ => hu.frame r hr, ?_⟩
    · simp [c, b, a, cell, hu.index_frame 6 (by decide)]
    · simp [c, b, a, cell, hu.index_frame 5 (by decide)]
    · simp [c, b, a, cell, hu.index_frame 7 (by decide)]
    · intro r hr
      simp [c, b, a, Memory.putIndex, Function.update_of_ne (by omega : r ≠ 0), Function.update_of_ne (by omega : r ≠ 1), Function.update_of_ne (by omega : r ≠ 2),
        Function.update_of_ne (by omega : r ≠ 3), hu.index_frame r hr]
  obtain ⟨t, ev, ht⟩ := forRange_invariant_exact (safe := Memory.AllData P)
    (body := scaleBody s) 0 4 n (1+(1+(1+(1+(1+(s+(s+s)))))))
    (ScaleAt P s m n) c hc init
    (fun j v hv => ⟨hv.safe, hv.count, (hv.index_frame 4 le_rfl).trans layout.length⟩) (by
      intro j hj v hv
      have hn : v.data (v.index 2) = num s m j := by
        rw [hv.num_ptr]
        exact hv.frame _ (layout.num_scratch j hj) (fun l hl => layout.num_preserved j hj l (hl.trans hj))
      have hd : v.data (v.index 1) = den s m j := by
        rw [hv.den_ptr]
        exact hv.frame _ (layout.den_scratch j hj) (fun l hl => layout.den_preserved j hj l (hl.trans hj))
      let x := v.putData 4 (v.data (v.index 2))
      let y := x.putData 2 (x.data (x.index 1))
      let d := y.putData 2 (y.data 0 / y.data 2)
      let w := d.putData 4 (d.data 4 * d.data 2)
      let o := w.putData (w.index 3) (w.data 4)
      have hout : w.index 3 = cell s m 7 j := hv.out_ptr
      have haddr : v.index 1 ≠ 4 := by
        rw [hv.den_ptr]
        exact (layout.den_scratch j hj).2.2
      have hden : y.data 2 = den s m j := by
        simp [y, x, hd, haddr]
      have hquot : y.data 0 / y.data 2 = product s m n / den s m j := by
        rw [hden]
        simp [y, x, hv.product_eq]
      have hval : d.data 4 * d.data 2 = value s m n j := by
        simp only [d, Memory.putData_ne _ (by decide : 4 ≠ 2), Memory.putData_same, hquot, value]
        simp [y, x, hn]
      have hx : x.AllData P := hv.safe.putData 4 (hv.safe _)
      have hy : y.AllData P := hx.putData 2 (hx _)
      have hD : d.AllData P := hy.putData 2 (hquot.symm ▸ h.quotient j hj)
      have hw : w.AllData P := hD.putData 4 (hval.symm ▸ h.result j hj)
      have ho : o.AllData P := hw.putData _ (hw _)
      have el := op_load v 4 2 hv.safe hx
      have er := op_load x 2 1 hx hy
      have ed := op_div y 2 0 2 (hden.symm ▸ h.nonzero j hj) hy hD
      have em := op_mul d 4 4 2 hD hw
      have eo := op_store w 3 4 hw ho
      let p := o.putIndex 1 (o.index 1+s)
      let q := p.putIndex 2 (p.index 2+s)
      let f := q.putIndex 3 (q.index 3+s)
      have hp : p.AllData P := ho.putIndex 1 _
      have hq : q.AllData P := hp.putIndex 2 _
      have hf : f.AllData P := hq.putIndex 3 _
      refine ⟨f, el.seq (er.seq (ed.seq (em.seq (eo.seq
        ((advance_correct 1 s o ho).seq ((advance_correct 2 s p hp).seq (advance_correct 3 s q hq))))))), ?_⟩
      have outFrame (r : ℕ) (hs : OutsideScratch r) (hr : r ≠ cell s m 7 j) : o.data r = v.data r := by
        simp only [o, hout, Memory.putData_ne _ hr]
        simp [w, d, y, x, hs.2.2, hs.2.1]
      refine ⟨hf.putIndex 0 _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [f, q, p, o, w, d, y, x, hv.count]
      · simp [f, q, p, o, w, d, y, x, hv.den_ptr, cell_succ]
      · simp [f, q, p, o, w, d, y, x, hv.num_ptr, cell_succ]
      · simp [f, q, p, o, w, d, y, x, hv.out_ptr, cell_succ]
      · have h0 : 0 ≠ cell s m 7 j := (layout.out_scratch j hj).1.symm
        change o.data 0 = product s m n
        simp only [o, hout, Memory.putData_ne _ h0]
        simp [w, d, y, x, hv.product_eq]
      · intro l hl
        change o.data (cell s m 7 l) = value s m n l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl' | rfl
        · have hne : cell s m 7 l ≠ cell s m 7 j := by
            exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hl' layout.stride_pos) _).ne
          rw [outFrame _ (layout.out_scratch l (hl'.trans hj)) hne, hv.written _ hl']
        · simp only [o, hout, Memory.putData_same]
          simp only [w, Memory.putData_same, hval]
      · intro r hr ho'
        exact (outFrame r hr (ho' j (Nat.lt_succ_self _))).trans
          (hv.frame r hr (fun l hl => ho' l (hl.trans (Nat.lt_succ_self _))))
      · intro r hr
        simp [f, q, p, o, w, d, y, x, Memory.putIndex, Function.update_of_ne (by omega : r ≠ 0), Function.update_of_ne (by omega : r ≠ 1),
          Function.update_of_ne (by omega : r ≠ 2), Function.update_of_ne (by omega : r ≠ 3), hv.index_frame r hr])
  exact ⟨t, e₁.seq (e₂.seq (e₃.seq ev)), ht⟩

/-- A complete relocatable RAM execution from any caller containing this fixed code. -/
theorem row_correct (layout : Layout s m n) (h : ScalarSafety P s m n) :
    ∃ t, (fragment s).Run P m (cost s n) t ∧ ScaleAt P s m n n t := by
  obtain ⟨u, hp, hu⟩ := product_correct layout h
  obtain ⟨t, hs, ht⟩ := scale_correct layout h hu
  exact ⟨t, Callable.Fragment.Run.ofBlock (hp.seq hs), ht⟩

/-- For fixed physical stride the charged instruction count is linear in the row length. -/
theorem cost_eq (s n : ℕ) : cost s n = 9 + n * (13 + 4 * s) := by
  simp only [cost, productCost, scaleCost]
  ring

end EF1FPO.V5RowRAM
