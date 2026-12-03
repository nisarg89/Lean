import EF1FPO.StronglyPolynomial.ShortRows
import EF1FPO.StronglyPolynomial.RivalReadout
import EF1FPO.StronglyPolynomial.IndexShift
import OAI.Optimization.LinearProgramming.RAM.StrideCopy

/-! Contract for the grid's physical per-coordinate row. The main loop is independent
of row dimensions. Reuse index shifts, dense records, a strided weight copy, and the
already checked weak cutoff row with its common ambient width. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace EF1FPO.GridCell

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeCallback (Layout Persistent)
open V5NativeGridCodec (WidthPredicate)
open V5RamSize (Height)
abbrev Mem := Memory ℚ

def recordsPorts : RivalRecords.Ports := ⟨360,10,ShortRows.cursor,76,554,384,556,382,104,590⟩

def offsets : List (ℕ × List IndexShift.Loop) :=
  [(384,[(386,ShortRows.cursor),(388,554)]),
   (382,[(386,ShortRows.cursor),(388,76),(390,554)]),
   (122,[(386,ShortRows.cursor),(388,576)]),
   (136,[(386,ShortRows.cursor),(388,576)]),
   (394,[(386,576)])]

def startOps : List Boot.AddressOp :=
  [.copy 384 556,.copy 382 570,.copy 122 572,.copy 136 574]

def stage : Block :=
  .seq (Boot.program startOps) <|
  .seq (IndexShift.block 384 offsets[0]!.2) <|
  .seq (IndexShift.block 382 offsets[1]!.2) <|
  .seq (IndexShift.block 122 offsets[2]!.2) <|
  .seq (IndexShift.block 136 offsets[3]!.2) <|
  .seq (.op (.addrCopy 394 136)) <|
  .seq (IndexShift.block 394 offsets[4]!.2) <|
  .straight [.decr 394 394, .addrCopy 396 384, .addrCopy 398 588,
    .addrCopy 138 576, .addrCopy 410 554, .addrCopy 412 592,
    .addrCopy 414 594, .addrCopy 416 588, .incr 418 76, .addrCopy 420 590, .addrCopy 422 76]

def StageWrites (r : ℕ) : Prop :=
  r ∈ ([384,382,122,136,394,386,388,390,396,398,138,410,412,414,416,418,420,422] : List ℕ)

instance (r : ℕ) : Decidable (StageWrites r) := by unfold StageWrites; infer_instance

structure Staged (m t : Mem) : Prop where
  own : t.index 384 = m.index 556 + m.index ShortRows.cursor*m.index 554
  gain : t.index 382 = m.index 570 + m.index ShortRows.cursor*m.index 76*m.index 554
  raw : t.index 122 = m.index 572 + m.index ShortRows.cursor*m.index 576
  term : t.index 136 = m.index 574 + m.index ShortRows.cursor*m.index 576
  last : t.index 394 = (m.index 574 + m.index ShortRows.cursor*m.index 576 + m.index 576)-1
  copySrc : t.index 396 = t.index 384
  copyDst : t.index 398 = m.index 588
  gridCount : t.index 138 = m.index 576
  goods : t.index 410 = m.index 554
  vals : t.index 412 = m.index 592
  marks : t.index 414 = m.index 594
  rawWeights : t.index 416 = m.index 588
  exponent : t.index 418 = m.index 76+1
  records : t.index 420 = m.index 590
  rivals : t.index 422 = m.index 76
  data : t.data = m.data
  frame : ∀ r, ¬ StageWrites r → t.index r = m.index r

def stageClock (m : Mem) : ℕ :=
  17 + (offsets.map fun q => IndexShift.cost m q.2).sum

theorem stage_run (P : ℚ → Prop) (m : Mem) (safe : m.AllData P) :
    ∃ t, (.ofBlock stage : Fragment).Run P m (stageClock m) t ∧ Staged m t := by
  let a := Boot.applyOps startOps m
  have seed := Boot.ops_spec P startOps m safe
  have af (r : ℕ) (hr : r ∉ ([384,382,122,136] : List ℕ)) : a.index r = m.index r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [a, startOps, Boot.applyOps, Boot.AddressOp.apply, hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]
  let own := [(386,ShortRows.cursor),(388,554)]
  let gain := [(386,ShortRows.cursor),(388,76),(390,554)]
  let term := [(386,ShortRows.cursor),(388,576)]
  let last := [(386,576)]
  have place₁ : IndexShift.Layout 384 own := by
    refine ⟨by decide, ?_⟩
    intro r h
    simp [IndexShift.sizes,own] at h
    rcases h with rfl | rfl <;> decide
  have place₂ : IndexShift.Layout 382 gain := by
    refine ⟨by decide, ?_⟩
    intro r h
    simp [IndexShift.sizes,gain] at h
    rcases h with rfl | rfl | rfl <;> decide
  have place₃ : IndexShift.Layout 122 term := by
    refine ⟨by decide, ?_⟩
    intro r h
    simp [IndexShift.sizes,term] at h
    rcases h with rfl | rfl <;> decide
  have place₄ : IndexShift.Layout 136 term := by
    refine ⟨by decide, ?_⟩
    intro r h
    simp [IndexShift.sizes,term] at h
    rcases h with rfl | rfl <;> decide
  have place₅ : IndexShift.Layout 394 last := by
    refine ⟨by decide, ?_⟩
    intro r h
    simp [IndexShift.sizes,last] at h
    subst r
    decide
  obtain ⟨b, eb, bd, bx, bf⟩ := IndexShift.block_run P 384 own a place₁ seed.safe_end
  obtain ⟨c, ec, cd, cx, cf⟩ := IndexShift.block_run P 382 gain b place₂ eb.safe_end
  obtain ⟨d, ed, dd, dx, df⟩ := IndexShift.block_run P 122 term c place₃ ec.safe_end
  obtain ⟨e, ee, eeD, ex, ef⟩ := IndexShift.block_run P 136 term d place₄ ed.safe_end
  let h := e.putIndex 394 (e.index 136)
  have eh : Block.Eval (Memory.AllData P) (.op (.addrCopy 394 136)) e 1 h :=
    .op_addrCopy _ _ _ ee.safe_end ee.safe_end
  obtain ⟨i, ei, idata, ix, ifr⟩ := IndexShift.block_run P 394 last h place₅ eh.safe_end
  let tail : List Boot.AddressOp := [.decr 394 394,.copy 396 384,.copy 398 588,
    .copy 138 576,.copy 410 554,.copy 412 592,.copy 414 594,.copy 416 588,
    .incr 418 76,.copy 420 590,.copy 422 76]
  let t := Boot.applyOps tail i
  have finish := Boot.ops_spec P tail i ei.safe_end
  have ab (r : ℕ) (hr : ¬StageWrites r) : a.index r = m.index r := af r (by
    unfold StageWrites at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at *
    tauto)
  have before (r : ℕ) (hr : ¬StageWrites r) : i.index r = m.index r := by
    have ne (k : ℕ) (hk : StageWrites k) : r ≠ k := fun q => hr (q.symm ▸ hk)
    have w384 := ne 384 (by decide)
    have w382 := ne 382 (by decide)
    have w122 := ne 122 (by decide)
    have w136 := ne 136 (by decide)
    have w394 := ne 394 (by decide)
    have w386 := ne 386 (by decide)
    have w388 := ne 388 (by decide)
    have w390 := ne 390 (by decide)
    rw [ifr r (by simp [IndexShift.counters,last,w394,w386]),
      Memory.putIndex_ne _ w394, ef r (by simp [IndexShift.counters,term,w136,w386,w388]),
      df r (by simp [IndexShift.counters,term,w122,w386,w388]),
      cf r (by simp [IndexShift.counters,gain,w382,w386,w388,w390]),
      bf r (by simp [IndexShift.counters,own,w384,w386,w388]), ab r hr]
  have keep (r : ℕ) (hr : ¬ StageWrites r) :
      a.index r = m.index r ∧ b.index r = m.index r ∧ c.index r = m.index r ∧ d.index r = m.index r ∧
        h.index r = m.index r := by
    have ne (k : ℕ) (hk : StageWrites k) : r ≠ k := fun q => hr (q.symm ▸ hk)
    have ha := ab r hr
    have hb := (bf r (by simp [IndexShift.counters,own,ne 384 (by decide),ne 386 (by decide),ne 388 (by decide)])).trans ha
    have hc := (cf r (by simp [IndexShift.counters,gain,ne 382 (by decide),ne 386 (by decide),
      ne 388 (by decide),ne 390 (by decide)])).trans hb
    have hd := (df r (by simp [IndexShift.counters,term,ne 122 (by decide),ne 386 (by decide),ne 388 (by decide)])).trans hc
    have he := (ef r (by simp [IndexShift.counters,term,ne 136 (by decide),ne 386 (by decide),ne 388 (by decide)])).trans hd
    exact ⟨ha,hb,hc,hd,(Memory.putIndex_ne _ (ne 394 (by decide)) _).trans he⟩
  have dm : i.data = m.data := idata.trans (eeD.trans (dd.trans (cd.trans (bd.trans (Boot.ops_data _ _)))))
  have ownEq : i.index 384 = m.index 556+m.index ShortRows.cursor*m.index 554 := by
    rw [ifr 384 (by decide), Memory.putIndex_ne _ (by decide : 384 ≠ 394), ef 384 (by decide),
      df 384 (by decide), cf 384 (by decide), bx]
    simp [a, startOps,Boot.applyOps,Boot.AddressOp.apply,IndexShift.offset,own,ShortRows.cursor]
  have gainEq : i.index 382 = m.index 570+m.index ShortRows.cursor*m.index 76*m.index 554 := by
    rw [ifr 382 (by decide), Memory.putIndex_ne _ (by decide : 382 ≠ 394), ef 382 (by decide),
      df 382 (by decide), cx, bf 382 (by decide)]
    simp [a, startOps,Boot.applyOps,Boot.AddressOp.apply,IndexShift.offset,gain,
      (keep ShortRows.cursor (by decide)).2.1, (keep 76 (by decide)).2.1, (keep 554 (by decide)).2.1,
      Nat.mul_assoc]
  have rawEq : i.index 122 = m.index 572+m.index ShortRows.cursor*m.index 576 := by
    rw [ifr 122 (by decide), Memory.putIndex_ne _ (by decide : 122 ≠ 394), ef 122 (by decide),
      dx, cf 122 (by decide), bf 122 (by decide)]
    simp [a, startOps,Boot.applyOps,Boot.AddressOp.apply,IndexShift.offset,term,
      (keep ShortRows.cursor (by decide)).2.2.1, (keep 576 (by decide)).2.2.1]
  have earlyTerm : e.index 136 = m.index 574+m.index ShortRows.cursor*m.index 576 := by
    rw [ex,df 136 (by decide), cf 136 (by decide), bf 136 (by decide)]
    simp [a, startOps,Boot.applyOps,Boot.AddressOp.apply,IndexShift.offset,term,
      (keep ShortRows.cursor (by decide)).2.2.2.1, (keep 576 (by decide)).2.2.2.1]
  have termEq : i.index 136 = m.index 574+m.index ShortRows.cursor*m.index 576 := by
    rw [ifr 136 (by decide), Memory.putIndex_ne _ (by decide : 136 ≠ 394), earlyTerm]
  have hend576 : h.index 576 = m.index 576 := (keep 576 (by decide)).2.2.2.2
  have lastEq : i.index 394 = m.index 574+m.index ShortRows.cursor*m.index 576+m.index 576 := by
    rw [ix]
    rw [show IndexShift.offset h last = m.index 576 by simp [IndexShift.offset, last, hend576]]
    simp [h,earlyTerm]
  have iFrame (r : ℕ) (hr : ¬ StageWrites r) : t.index r = m.index r := by
    have ne (k : ℕ) (hk : StageWrites k) : r ≠ k := fun q => hr (q.symm ▸ hk)
    simp [t,tail,Boot.applyOps,Boot.AddressOp.apply, ne 394 (by decide),ne 396 (by decide),ne 398 (by decide),
      ne 138 (by decide),ne 410 (by decide),ne 412 (by decide),ne 414 (by decide),ne 416 (by decide),
      ne 418 (by decide),ne 420 (by decide),ne 422 (by decide),before r hr]
  have actual : Staged m t := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,(Boot.ops_data _ _).trans dm,iFrame⟩
    all_goals simp [t,tail,Boot.applyOps,Boot.AddressOp.apply,ownEq,gainEq,rawEq,termEq,lastEq,
      before 554 (by decide),before 576 (by decide),before 588 (by decide),before 592 (by decide),
      before 594 (by decide),before 76 (by decide),before 590 (by decide)]
  have cost₁ := (IndexShift.same_inputs m a own (fun r rmem => (keep r (by simp [IndexShift.sizes,own] at rmem; rcases rmem with rfl|rfl <;> decide)).1)).1
  have cost₂ := (IndexShift.same_inputs m b gain (fun r rmem => (keep r (by simp [IndexShift.sizes,gain] at rmem; rcases rmem with rfl|rfl|rfl <;> decide)).2.1)).1
  have cost₃ := (IndexShift.same_inputs m c term (fun r rmem => (keep r (by simp [IndexShift.sizes,term] at rmem; rcases rmem with rfl|rfl <;> decide)).2.2.1)).1
  have cost₄ := (IndexShift.same_inputs m d term (fun r rmem => (keep r (by simp [IndexShift.sizes,term] at rmem; rcases rmem with rfl|rfl <;> decide)).2.2.2.1)).1
  have cost₅ := (IndexShift.same_inputs m h last (fun r rmem => (keep r (by simp [IndexShift.sizes,last] at rmem; subst r; decide)).2.2.2.2)).1
  have exec := seed.seq (eb.seq (ec.seq (ed.seq (ee.seq (eh.seq (ei.seq finish))))))
  have native : (Fragment.ofBlock stage).Run P m
      (4+(IndexShift.cost a own+(IndexShift.cost b gain+(IndexShift.cost c term+
        (IndexShift.cost d term+(1+(IndexShift.cost h last+11))))))) t := Fragment.Run.ofBlock exec
  refine ⟨t,native.mono ?_,actual⟩
  unfold stageClock
  simp only [offsets, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    cost₁,cost₂,cost₃,cost₄,cost₅,own,gain,term,last]
  omega

def weights : Block := StrideCopy.block false 396 398 400 554 14 1 2

def clips : Block := .straight
  [.load 7 136, .load 9 394, .copy 11 64, .add 11 11 11, .add 11 11 64,
   .const 14 1, .add 11 11 14, .const 14 0, .sub 11 14 11]

theorem clips_run (m : Mem) (P : ℚ → Prop) (C : ℕ) (safe : m.AllData P)
    (cap : m.data 64 = C) (last : m.index 394 ≠ 7)
    (wide : ∀ z ∈ ([0,1,C,2*(C : ℚ),3*(C : ℚ),3*(C : ℚ)+1,-(3*(C : ℚ)+1)] : List ℚ), P z) :
    ∃ t, (.ofBlock clips : Fragment).Run P m 9 t ∧
      t.data 7 = m.data (m.index 136) ∧ t.data 9 = m.data (m.index 394) ∧
      t.data 11 = -(3*(C : ℚ)+1) ∧ t.index = m.index ∧
      ∀ r, r ∉ ([7,9,11,14] : List ℕ) → t.data r = m.data r := by
  let a := m.putData 7 (m.data (m.index 136))
  let b := a.putData 9 (m.data (m.index 394))
  let c := b.putData 11 C
  let d := c.putData 11 (2*(C : ℚ))
  let e := d.putData 11 (3*(C : ℚ))
  let f := e.putData 14 1
  let h := f.putData 11 (3*(C : ℚ)+1)
  let i := h.putData 14 0
  let t := i.putData 11 (-(3*(C : ℚ)+1))
  have wa : a.AllData P := safe.putData _ (safe _)
  have wb : b.AllData P := wa.putData _ (safe _)
  have wc : c.AllData P := wb.putData _ (wide _ (by simp))
  have wd : d.AllData P := wc.putData _ (wide _ (by simp))
  have we : e.AllData P := wd.putData _ (wide _ (by simp))
  have wf : f.AllData P := we.putData _ (wide _ (by simp))
  have wh : h.AllData P := wf.putData _ (wide _ (by simp))
  have wi : i.AllData P := wh.putData _ (wide _ (by simp))
  have wt : t.AllData P := wi.putData _ (wide _ (by simp))
  have aRun : Block.Eval (Memory.AllData P) (.op (.load 7 136)) m 1 a :=
    .op_load _ _ _ safe wa
  have bRun : Block.Eval (Memory.AllData P) (.op (.load 9 394)) a 1 b := by
    have v : a.data (a.index 394) = m.data (m.index 394) :=
      Memory.putData_ne _ last _
    simpa only [v,b] using Block.Eval.op_load a 9 394 wa (wa.putData _ (wa _))
  have cRun : Block.Eval (Memory.AllData P) (.op (.copy 11 64)) b 1 c := by
    have v : b.data 64 = C := by simp [a,b,cap]
    simpa only [v,c] using Block.Eval.op_copy b 11 64 wb (wb.putData _ (wb _))
  have dRun : Block.Eval (Memory.AllData P) (.op (.add 11 11 11)) c 1 d := by
    have v : c.data 11+c.data 11 = 2*(C : ℚ) := by simp [c,two_mul]
    simpa only [d,v] using Block.Eval.op_add c 11 11 11 wc (v.symm ▸ wd)
  have eRun : Block.Eval (Memory.AllData P) (.op (.add 11 11 64)) d 1 e := by
    have v : d.data 11+d.data 64 = 3*(C : ℚ) := by simp [d,c,b,a,cap]; ring
    simpa only [e,v] using Block.Eval.op_add d 11 11 64 wd (v.symm ▸ we)
  have fRun : Block.Eval (Memory.AllData P) (.op (.const 14 1)) e 1 f :=
    .op_const _ _ _ we wf
  have hRun : Block.Eval (Memory.AllData P) (.op (.add 11 11 14)) f 1 h := by
    have v : f.data 11+f.data 14 = 3*(C : ℚ)+1 := by simp [f,e]
    simpa only [h,v] using Block.Eval.op_add f 11 11 14 wf (v.symm ▸ wh)
  have iRun : Block.Eval (Memory.AllData P) (.op (.const 14 0)) h 1 i :=
    .op_const _ _ _ wh wi
  have tRun : Block.Eval (Memory.AllData P) (.op (.sub 11 14 11)) i 1 t := by
    have v : i.data 14-i.data 11 = -(3*(C : ℚ)+1) := by simp [i,h]
    simpa only [t,v] using Block.Eval.op_sub i 11 14 11 wi (v.symm ▸ wt)
  have go : Block.Eval (Memory.AllData P) clips m 9 t :=
    aRun.seq (bRun.seq (cRun.seq (dRun.seq (eRun.seq (fRun.seq (hRun.seq (iRun.seq (tRun.seq (.skip wt)))))))))
  refine ⟨t, Fragment.Run.ofBlock go, by simp [t,i,h,f,e,d,c,b,a],
    by simp [t,i,h,f,e,d,c,b], by simp [t], rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
  simp [t,i,h,f,e,d,c,b,a,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]

def fragment : Fragment := .seq (.ofBlock stage) <|
  .seq (RivalRecords.fragment recordsPorts) <|
  .seq (.ofBlock weights) <|
  .seq (.ofBlock clips) V5GridRowsRAM.fragment

instance : fragment.FixedAccess := by
  unfold fragment
  infer_instance

def workspace (ref : Mem) (J : Instance) (r : ℕ) : Prop :=
  (ref.index 588 ≤ r ∧ r < ref.index 588+2*J.m) ∨
  (ref.index 592 ≤ r ∧ r < ref.index 592+2*J.m) ∨
  (ref.index 594 ≤ r ∧ r < ref.index 594+2*J.m) ∨
  (ref.index 590 ≤ r ∧ r < ref.index 590+6*(J.n*J.m))

def headerWrites (r : ℕ) : Prop := RivalRecords.IndexScratch recordsPorts r ∨
  r ∈ ([384,382,122,136,394,386,388,390,396,398,400,138,410,412,414,416,418,420,422,
    50,52,54,56,58,60,62,120,134,126] : List ℕ) ∨ (r < 26 ∧ r%2 = 0)

def ReadOnly (L : Layout) (a k : ℕ) : Prop := 64 ≤ a ∧ a+k ≤ L.send

structure Setup (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (c : V5Grid.Solver.Primitive J → ℚ) (L : Layout) (ref : Mem)
    (C U H V W : ℕ) : Prop where
  dataLo : L.dataLo = 64
  cap : 64 < L.send ∧ ref.data 64 = C
  saved : ∀ r ∈ ([74,76,104,554,556,570,572,574,576,588,590,592,594] : List ℕ), L.saved r
  apart : ∀ r, L.saved r → ¬ headerWrites r ∧ ¬ workspace ref J r
  goods : ref.index 554 = J.m
  agents : ref.index 76 = J.n
  levels : ref.index 576 = Fintype.card (V5Grid.Index J.n)
  valuations : ReadOnly L (ref.index 556) (J.n*J.m)
  levelFactors : ReadOnly L (ref.index 572) (J.n * ref.index 576)
  levelCosts : ReadOnly L (ref.index 574) (J.n * ref.index 576)
  gainCosts : ReadOnly L (ref.index 570) (J.n*J.n*J.m)
  values : ∀ i : J.Agent, ∀ g : J.Good, ref.data (ref.index 556+i.val*J.m+g.val) = J.v i g
  raw : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n,
    ref.data (ref.index 572+i.val*ref.index 576+a.val) = V5Grid.level J.n (b i) phi a
  terms : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n, ref.data (ref.index 574+i.val*ref.index 576+a.val) =
    c (V5Grid.Solver.Primitive.level J i a)
  gains : ∀ (i j : J.Agent) (g : J.Good),
    ref.data (ref.index 570+(i.val*J.n+j.val)*J.m+g.val) = c (V5Grid.Solver.Primitive.gain J i j g)
  raw_width : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n,
    0 ≤ V5Grid.level J.n (b i) phi a ∧ ratBits (V5Grid.level J.n (b i) phi a) ≤ V
  weight_width : ∀ i : J.Agent, ∀ g : J.Good, 0 ≤ J.v i g ∧ ratBits (J.v i g) ≤ V
  gate_width : V5CutoffRAM.width V J.m (J.n+1) ≤ W
  short_height : ∀ p, -(C : ℚ) ≤ c p ∧ c p ≤ C ∧ Height H (c p)
  leaf_height : ∀ (z : ℚ), -(C : ℚ) ≤ z → z ≤ C → Height U z → ∀ p, Height H (z+c p)
  height_to_width : 3+2*H ≤ W
  prefix_width : ∀ z ∈ ([0,1,C,2*(C : ℚ),3*(C : ℚ),3*(C : ℚ)+1,-(3*(C : ℚ)+1)] : List ℚ), ratBits z ≤ W
  requestRoom : L.send ≤ ref.index 74 ∧ ref.index 74+J.n ≤ ref.index 104
  slabs : ref.index 104+J.n ≤ ref.index 588 ∧ 600 ≤ ref.index 588 ∧
    ref.index 588+2*J.m ≤ ref.index 592 ∧ ref.index 592+2*J.m ≤ ref.index 594 ∧
    ref.index 594+2*J.m ≤ ref.index 590 ∧ ref.index 590+6*(J.n*J.m) ≤ L.recv
  recordEven : ref.index 590 % 2 = 0

def clock (J : Instance) : ℕ :=
  let n := J.n
  let e := J.m
  let k := V5GridLevelsRAM.span n
  100+n*(e*(4*n+20)+6*n+10*k+60)+20*e+10*k+
    RivalRecords.count n e+V5GridRowsRAM.count e n (n+1) k

theorem run (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (c : V5Grid.Solver.Primitive J → ℚ) (L : Layout) (ref : Mem) (C U H V W : ℕ)
    (setup : Setup J b phi c L ref C U H V W) :
    ShortRows.Cell ((V5Grid.Solver.system J b phi).eval c) fragment L ref C U H W (clock J) := by
  constructor
  intro x i s m xbound xheight safe ctx cursor pr out point
  let P := WidthPredicate W
  have get (r : ℕ) (hr : r ∈ ([74,76,104,554,556,570,572,574,576,588,590,592,594] : List ℕ)) :
      m.index r = ref.index r := ctx.2.2.1 r (setup.saved r hr)
  have n : m.index 76 = J.n := (get 76 (by decide)).trans setup.agents
  have e : m.index 554 = J.m := (get 554 (by decide)).trans setup.goods
  have k : m.index 576 = Fintype.card (V5Grid.Index J.n) := (get 576 (by decide)).trans setup.levels
  obtain ⟨a, prep, staged⟩ := stage_run P m safe
  have wRoom := setup.slabs.1
  have wHigh := setup.slabs.2.1
  have vRoom := setup.slabs.2.2.1
  have markRoom := setup.slabs.2.2.2.1
  have recRoom := setup.slabs.2.2.2.2.1
  have send := setup.requestRoom.1
  have replyRoom := setup.requestRoom.2
  have hh (r : ℕ) (hr : r ∉ ([384,382,122,136,394,386,388,390,396,398,138,410,412,414,416,418,420,422] : List ℕ)) :
      a.index r = m.index r := staged.frame r hr
  have own : a.index 384 = ref.index 556+i.val*J.m := by
    rw [staged.own, get 556 (by decide), cursor, e]
  have gain : a.index 382 = ref.index 570+i.val*J.n*J.m := by
    rw [staged.gain, get 570 (by decide), cursor, n, e]
  have raw : a.index 122 = ref.index 572+i.val*ref.index 576 := by
    rw [staged.raw, get 572 (by decide), get 576 (by decide), cursor]
  have term : a.index 136 = ref.index 574+i.val*ref.index 576 := by
    rw [staged.term, get 574 (by decide), get 576 (by decide), cursor]
  have last : a.index 394 = (ref.index 574+i.val*ref.index 576+ref.index 576)-1 := by
    rw [staged.last, get 574 (by decide), get 576 (by decide), cursor]
  let R := recordsPorts
  have ra : a.index R.agent = i.val := (hh _ (by decide)).trans cursor
  have rn : a.index R.agents = J.n := (hh _ (by decide)).trans n
  have rg : a.index R.goods = J.m := (hh _ (by decide)).trans e
  have rm : a.index R.matrix = ref.index 556 := (hh _ (by decide)).trans (get _ (by decide))
  have rr : a.index R.records = ref.index 590 := (hh _ (by decide)).trans (get _ (by decide))
  have rx : a.index R.coordinates = ref.index 104 := (hh _ (by decide)).trans (get _ (by decide))
  have newDense (r : ℕ) : RivalRecords.Out R a J.n J.m r ↔
      ref.index 590 ≤ r ∧ r < ref.index 590+6*(J.n*J.m) := by
    unfold RivalRecords.Out
    rw [rr]
  have readData (r : ℕ) (lo : 64 ≤ r) (hi : r < L.send) : a.data r = ref.data r := by
    rw [staged.data]
    exact ctx.2.2.2 r (by rwa [setup.dataLo]) hi
  have boundVal (j g : ℕ) (hj : j < J.n) (hg : g < J.m) :
      64 ≤ ref.index 556+j*J.m+g ∧ ref.index 556+j*J.m+g < L.send := by
    have h := V5GridGainsRAM.flatten_lt hj hg
    have lo := setup.valuations.1
    have hi := setup.valuations.2
    omega
  have boundGain (j g : ℕ) (hj : j < J.n) (hg : g < J.m) :
      64 ≤ ref.index 570+(i.val*J.n+j)*J.m+g ∧ ref.index 570+(i.val*J.n+j)*J.m+g < L.send := by
    have flat := V5GridGainsRAM.flatten_lt (V5GridGainsRAM.flatten_lt i.isLt hj) hg
    have lo := setup.gainCosts.1
    have hi := setup.gainCosts.2
    omega
  have noData (r : ℕ) (lo : 64 ≤ r) (hi : r < L.send) :
      ¬ RivalRecords.ScalarScratch R r ∧ ¬ RivalRecords.Out R a J.n J.m r := by
    refine ⟨?_, fun h => ?_⟩
    · change ¬(10 ≤ r ∧ r ≤ 12)
      omega
    · have large := ((newDense _).1 h).1
      omega
  have outsideIndex (r : ℕ) (h : 380 < r ∨ r < 360) : ¬ RivalRecords.IndexScratch R r := by
    rintro ⟨j, hj, eq⟩
    change r = 360+2*j at eq
    omega
  have layout : RivalRecords.Layout R a J.n J.m := by
    refine ⟨⟨rn,rg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have loc : 380 < r ∨ r < 360 := by
        simp [R, recordsPorts, ShortRows.cursor] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      refine ⟨outsideIndex _ loc, fun h => ?_⟩
      have large := ((newDense _).1 h).1
      simp [R, recordsPorts, ShortRows.cursor] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · intro r hr
      exact outsideIndex r (.inl (by have h := ((newDense _).1 hr).1; omega))
    · intro r hr
      have h := ((newDense _).1 hr).1
      change ¬(10 ≤ r ∧ r ≤ 12)
      omega
    · intro g hg
      change ¬RivalRecords.ScalarScratch R (a.index 384+g) ∧ ¬ RivalRecords.Out R a J.n J.m (a.index 384+g)
      rw [own]
      exact noData _ (boundVal i.val g i.isLt hg).1 (boundVal i.val g i.isLt hg).2
    · intro j hj g hg
      rw [rm]
      exact noData _ (boundVal j g hj hg).1 (boundVal j g hj hg).2
    · intro j hj g hg
      change ¬RivalRecords.ScalarScratch R (a.index 382+j*J.m+g) ∧ ¬ RivalRecords.Out R a J.n J.m (a.index 382+j*J.m+g)
      rw [gain, show ref.index 570+i.val*J.n*J.m+j*J.m+g = ref.index 570+(i.val*J.n+j)*J.m+g by ring]
      exact noData _ (boundGain j g hj hg).1 (boundGain j g hj hg).2
  obtain ⟨d, recordsRun, packet⟩ := RivalRecords.run R a J.n J.m P layout prep.safe_end
    (setup.prefix_width _ (by simp)) (setup.prefix_width _ (by simp))
  have same (r : ℕ) (hs : r < 600) (hi : 380 < r ∨ r < 360) : d.index r = a.index r :=
    packet.indexFrame r (outsideIndex r hi) (fun h => by
      have lo := ((newDense _).1 (RivalRecords.indexOut_out h)).1
      omega)
  have sameHigh (r : ℕ) (hi : 380 < r) (lo : r < ref.index 590) : d.index r = a.index r :=
    packet.indexFrame r (outsideIndex r (.inl hi)) (fun h => by
      have L := ((newDense _).1 (RivalRecords.indexOut_out h)).1
      omega)
  have src : d.index 396 = ref.index 556+i.val*J.m := (same 396 (by decide) (.inl (by decide))).trans
    (staged.copySrc.trans own)
  have dst : d.index 398 = ref.index 588 := (same 398 (by decide) (.inl (by decide))).trans
    (staged.copyDst.trans (get 588 (by decide)))
  have dGoods : d.index 554 = J.m :=
    (same 554 (by decide) (.inl (by decide))).trans ((hh 554 (by decide)).trans e)
  have dRead (r : ℕ) (lo : 64 ≤ r) (hi : r < L.send) : d.data r = ref.data r := by
    obtain ⟨hl, hr⟩ := noData r lo hi
    exact (packet.dataFrame r hl hr).trans (readData r lo hi)
  obtain ⟨f, weightsRun, weight, weightsDF, _, _, _, weightsIF⟩ := StrideCopy.block_correct P d false
    396 398 400 554 14 1 2 J.m recordsRun.safe_end dGoods (by decide) (by decide)
    (by intro h; contradiction) (by
      intro j hj
      have q := (boundVal i.val j i.isLt hj).1
      simp [StrideCopy.address_forward,src]
      omega)
    (by intro j hj; simp [StrideCopy.address_forward,dst]; omega)
    (by intro u g hu hg
        have lim := (boundVal i.val g i.isLt hg).2
        simp [StrideCopy.address_forward,dst,src]
        omega)
  have fWeight (g : J.Good) : f.data (ref.index 588+2*g.val) = J.v i g := by
    have q := boundVal i.val g.val i.isLt g.isLt
    simpa only [StrideCopy.address_forward, dst, src, Nat.one_mul, dRead _ q.1 q.2, setup.values]
      using weight g.val g.isLt
  have wf (r : ℕ) (hr : r ≠ 14) (out : r < ref.index 588 ∨ ref.index 588+2*J.m ≤ r) :
      f.data r = d.data r := weightsDF r hr (fun j hj => by
    simp [StrideCopy.address_forward,dst]; omega)
  have fRead (r : ℕ) (lo : 64 ≤ r) (hi : r < L.send) : f.data r = ref.data r :=
    (wf r (by omega) (.inl (by omega))).trans (dRead r lo hi)
  have cVal : f.data 64 = (C : ℚ) :=
    (fRead 64 (by omega) setup.cap.1).trans setup.cap.2
  have fTerm : f.index 136 = ref.index 574+i.val*ref.index 576 :=
    (weightsIF 136 (by decide) (by decide) (by decide)).trans
      ((same 136 (by decide) (.inr (by decide))).trans term)
  have fLast : f.index 394 = (ref.index 574+i.val*ref.index 576+ref.index 576)-1 :=
    (weightsIF 394 (by decide) (by decide) (by decide)).trans
      ((same 394 (by decide) (.inl (by decide))).trans last)
  obtain ⟨u, clipRun, clipsLo, clipsHi, clipsFloor, clipsIF, clipsDF⟩ := clips_run f P C weightsRun.safe_end
    cVal (by have h := setup.levelCosts.1; rw [fLast]; omega) setup.prefix_width
  let b₀ := V5GridRowsRAM.setupState u
  have ui (r : ℕ) (hr : r ≠ 396 ∧ r ≠ 398 ∧ r ≠ 400)
      (hs : ¬ RivalRecords.IndexScratch R r) (ho : ¬ RivalRecords.IndexOut R a J.n J.m r) :
      u.index r = a.index r := by
    rw [clipsIF, weightsIF r hr.1 hr.2.1 hr.2.2, packet.indexFrame r hs ho]
  have smallUI (r : ℕ) (hr : r ≠ 396 ∧ r ≠ 398 ∧ r ≠ 400)
      (hs : 380 < r ∨ r < 360) (lo : r < 600) : u.index r = a.index r := by
    rw [clipsIF, weightsIF r hr.1 hr.2.1 hr.2.2, same r lo hs]
  have uHeaders :
      u.index 410 = J.m ∧ u.index 412 = ref.index 592 ∧ u.index 414 = ref.index 594 ∧
      u.index 416 = ref.index 588 ∧ u.index 418 = J.n+1 ∧ u.index 420 = ref.index 590 ∧
      u.index 422 = J.n ∧ u.index 138 = ref.index 576 ∧
      u.index 122 = ref.index 572+i.val*ref.index 576 ∧
      u.index 136 = ref.index 574+i.val*ref.index 576 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.goods.trans e)
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.vals.trans (get 592 (by decide)))
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.marks.trans (get 594 (by decide)))
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.rawWeights.trans (get 588 (by decide)))
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.exponent.trans (by rw [n]))
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.records.trans (get 590 (by decide)))
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.rivals.trans n)
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans (staged.gridCount.trans (get 576 (by decide)))
      | exact (smallUI _ (by decide) (by decide) (by decide)).trans raw
      | rw [clipsIF,fTerm]
  obtain ⟨u50,u52,u54,u56,u58,u60,u62,u138,u122,u136⟩ := uHeaders
  have levelBound (base : ℕ) (protect : ReadOnly L base (J.n*ref.index 576))
      (t : V5Grid.Index J.n) : 64 ≤ base+i.val*ref.index 576+t.val ∧
        base+i.val*ref.index 576+t.val < L.send := by
    have wt : t.val < ref.index 576 := by
      rw [setup.levels, Fintype.card_fin]
      exact t.isLt
    have h := V5GridGainsRAM.flatten_lt i.isLt wt
    have lo := protect.1
    have hi := protect.2
    omega
  have lastIndex : (V5Grid.last J.n).val = ref.index 576-1 := by
    simp [V5Grid.last, setup.levels]
  have termLo := levelBound (ref.index 574) setup.levelCosts (0 : V5Grid.Index J.n)
  have termHi := levelBound (ref.index 574) setup.levelCosts (V5Grid.last J.n)
  have pureLo : u.data 7 = V5GridRowsRAM.lower J c i := by
    rw [clipsLo, fTerm]
    have eq : ref.index 574+i.val*ref.index 576+(0 : V5Grid.Index J.n).val =
        ref.index 574+i.val*ref.index 576 := by rfl
    rw [← eq, fRead _ termLo.1 termLo.2, setup.terms]
    rfl
  have pureHi : u.data 9 = V5GridRowsRAM.upper J c i := by
    have room : 0 < ref.index 576 := by simp [setup.levels]
    have eq : (ref.index 574+i.val*ref.index 576+ref.index 576)-1 =
        ref.index 574+i.val*ref.index 576+(V5Grid.last J.n).val := by
      rw [lastIndex]
      omega
    rw [clipsHi, fLast, eq, fRead _ termHi.1 termHi.2, setup.terms]
    rfl
  have initIdx (r : ℕ) (hr : r ∉ ([50,52,54,56,58,60,62,120,134] : List ℕ)) :
      b₀.index r = u.index r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hr
    simp [b₀,V5GridRowsRAM.setupState,V5GridRowsRAM.setupWrites,V5GridRowsRAM.Write.effect,
      h1,h2,h3,h4,h5,h6,h7,h8,h9]
  have initData (r : ℕ) (hr : r ∉ ([3,52,54,56,58,60] : List ℕ)) : b₀.data r = u.data r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hr
    simp [b₀,V5GridRowsRAM.setupState,V5GridRowsRAM.setupWrites,V5GridRowsRAM.Write.effect,
      h1,h2,h3,h4,h5,h6]
  have initH :
      b₀.index 50 = J.m ∧ b₀.index 52 = ref.index 592 ∧ b₀.index 54 = ref.index 594 ∧
      b₀.index 56 = ref.index 588 ∧ b₀.index 58 = J.n+1 ∧ b₀.index 60 = ref.index 590 ∧
      b₀.index 62 = J.n ∧ b₀.index 138 = ref.index 576 := by
    simp [b₀,V5GridRowsRAM.setupState,V5GridRowsRAM.setupWrites,V5GridRowsRAM.Write.effect,
      u50,u52,u54,u56,u58,u60,u62,u138]
  obtain ⟨a50,a52,a54,a56,a58,a60,a62,a138⟩ := initH
  have stableProtected (g r : ℕ) (keep : V5CutoffRAM.Kept r)
      (outside : r < ref.index 592 ∨
        (ref.index 592+2*J.m ≤ r ∧ r < ref.index 594) ∨ ref.index 594+2*J.m ≤ r) :
      V5RivalLevelsRAM.Protected b₀ r := by
    refine ⟨keep,?_,?_⟩
    · intro j hj eq
      unfold V5RivalLevelsRAM.valueCell V5CutoffRAM.cell at eq
      rw [a50] at hj
      rw [a52] at eq
      rcases outside with h|⟨h,_⟩|h <;> omega
    · intro j hj eq
      unfold V5RivalLevelsRAM.markCell V5CutoffRAM.cell at eq
      rw [a50] at hj
      rw [a54] at eq
      rcases outside with h|⟨_,h⟩|h <;> omega
  have inBand (j : ℕ) (hj : L.dataLo ≤ j) (hi : j < L.send) : V5RivalLevelsRAM.Protected b₀ j := by
    rw [setup.dataLo] at hj
    exact stableProtected 0 j (.inr (by omega)) (.inl (by omega))
  have uRead (r : ℕ) (lo : 64 ≤ r) (hi : r < L.send) : u.data r = ref.data r :=
    (clipsDF r (by simp; omega)).trans (fRead r lo hi)
  have uKeep (r : ℕ) (lo : 64 ≤ r) (hi : r < ref.index 588) : u.data r = m.data r := by
    have ap : ¬ RivalRecords.ScalarScratch R r := by change ¬(10 ≤ r ∧ r ≤ 12); omega
    have ar : ¬ RivalRecords.Out R a J.n J.m r := fun gone => by
      have h := ((newDense _).1 gone).1; omega
    calc
      u.data r = f.data r := clipsDF r (by simp; omega)
      _ = d.data r := wf r (by omega) (.inl hi)
      _ = a.data r := packet.dataFrame r ap ar
      _ = m.data r := congrFun staged.data r
  have odd (j : ℕ) (j31 : 31 ≤ j) (par : j%2 = 1) : u.index j = m.index j := by
    have safe : ¬ StageWrites j := by
      simp [StageWrites]; omega
    have noScratch : ¬RivalRecords.IndexScratch R j := by
      rintro ⟨a,_,eq⟩
      change j=360+2*a at eq
      omega
    have noRecord : ¬RivalRecords.IndexOut R a J.n J.m j := by
      rintro ⟨a',ha,g,hg,eq⟩
      simp [RivalRecords.recordCell, rr] at eq
      have even := setup.recordEven
      omega
    exact (ui j ⟨by omega,by omega,by omega⟩ noScratch noRecord).trans (staged.frame j safe)
  have tick (a' : V5Grid.Index J.n) (t : Mem) (steady : V5GridRowsRAM.Stable b₀ t)
      (factorPtr : t.index 120 = u.index 122+a'.val) (termPtr : t.index 134 = u.index 136+a'.val) :
      let v := V5GridRowsRAM.argsState t
      V5GridRowsRAM.Site J b phi c x i a' v ∧
      (∀ z < v.index 50*v.index 62, V5RivalLevelsRAM.flag v z → P (V5RivalLevelsRAM.leafValue v z)) ∧
      V5RivalLevelsRAM.Operands P false v := by
    let v := V5GridRowsRAM.argsState t
    have idx (j : ℕ) (hj : V5GridRowsRAM.IndexHeld j) : v.index j = b₀.index j := steady.index j hj
    have d50 := (idx 50 (by decide : V5GridRowsRAM.IndexHeld 50)).trans a50
    have d52 := (idx 52 (by decide : V5GridRowsRAM.IndexHeld 52)).trans a52
    have d54 := (idx 54 (by decide : V5GridRowsRAM.IndexHeld 54)).trans a54
    have d56 := (idx 56 (by decide : V5GridRowsRAM.IndexHeld 56)).trans a56
    have d58 := (idx 58 (by decide : V5GridRowsRAM.IndexHeld 58)).trans a58
    have d60 := (idx 60 (by decide : V5GridRowsRAM.IndexHeld 60)).trans a60
    have d62 := (idx 62 (by decide : V5GridRowsRAM.IndexHeld 62)).trans a62
    have view (j : ℕ) (hj : V5RivalLevelsRAM.Protected b₀ j) (h50 : j ≠ 50) (h3 : j ≠ 3) (h5 : j ≠ 5)
        (hs : j ∉ ([3,52,54,56,58,60] : List ℕ)) : v.data j = u.data j := by
      calc
        v.data j = t.data j := by simp [v,V5GridRowsRAM.argsState,h50,h5]
        _ = b₀.data j := steady.data j ⟨hj,h50,h3,h5⟩
        _ = u.data j := initData j hs
    have vg (j : ℕ) (hj : V5RivalLevelsRAM.Protected b₀ j) (h50 : j ≠ 50) (h3 : j ≠ 3) (h5 : j ≠ 5) :
        v.data j = b₀.data j := by
      simp [v,V5GridRowsRAM.argsState,h50,h5,steady.data j ⟨hj,h50,h3,h5⟩]
    have fromRef (j : ℕ) (lo : 64 ≤ j) (hi : j < L.send) : t.data j = ref.data j := by
      have jP := inBand j (by rwa [setup.dataLo]) hi
      exact (steady.data j ⟨jP,by omega,by omega,by omega⟩).trans
        ((initData j (by simp; omega)).trans (uRead j lo hi))
    obtain ⟨rawLo,rawHi⟩ := levelBound _ setup.levelFactors a'
    obtain ⟨termLo',termHi'⟩ := levelBound _ setup.levelCosts a'
    have factor : v.data 50 = V5Grid.level J.n (b i) phi a' := by
      simp [v,V5GridRowsRAM.argsState,factorPtr,u122,fromRef _ rawLo rawHi,setup.raw]
    have termCost : v.data 5 = c (V5Grid.Solver.Primitive.level J i a') := by
      simp [v,V5GridRowsRAM.argsState,termPtr,u136,fromRef _ termLo' termHi',setup.terms]
    have preserves (j : ℕ) (hp : V5RivalLevelsRAM.Protected b₀ j) :
        V5RivalLevelsRAM.Protected v j := by
      simpa only [V5RivalLevelsRAM.Protected,V5RivalLevelsRAM.valueCell,V5RivalLevelsRAM.markCell,
        V5CutoffRAM.cell,a50,a52,a54,d50,d52,d54] using hp
    have lowPred (j : ℕ) (hj : j < ref.index 592) (hk : V5CutoffRAM.Kept j) :
        V5RivalLevelsRAM.Protected b₀ j := stableProtected 0 j hk (.inl hj)
    have hRec (j : ℕ) (hj : ref.index 590 ≤ j) : V5RivalLevelsRAM.Protected b₀ j :=
      stableProtected 0 j (.inr (by omega)) (.inr (.inr (by omega)))
    have weightsAt (g : J.Good) : V5CutoffRAM.weight 2 v g.val = J.v i g := by
      unfold V5CutoffRAM.weight V5CutoffRAM.cell
      rw [d56]
      have h : ref.index 588+2*g.val < ref.index 592 := by have hh := g.isLt; omega
      rw [view _ (lowPred _ h (.inr (by omega))) (by omega) (by omega) (by omega) (by simp; omega),
        clipsDF _ (by simp; omega),fWeight]
    have values_at (j : ℕ) (hj : j < v.index 50) :
        64 ≤ V5RivalLevelsRAM.valueCell v j ∧ 64 ≤ V5RivalLevelsRAM.markCell v j := by
      simp only [V5RivalLevelsRAM.valueCell,V5RivalLevelsRAM.markCell,V5CutoffRAM.cell,d52,d54]
      omega
    have rowLayout : V5RivalLevelsRAM.Layout v := by
      refine ⟨fun j hj => (values_at j hj).1,fun j hj => (values_at j hj).2,?_,?_,?_,?_⟩
      · intro j hj g hg
        rw [d50] at hj
        simp only [V5RivalLevelsRAM.valueCell,V5RivalLevelsRAM.markCell,V5CutoffRAM.cell,d52,d54]
        omega
      · intro j hj
        rw [d50] at hj
        simp only [V5CutoffRAM.cell,d56]
        exact preserves _ (lowPred _ (by omega) (.inr (by omega)))
      · intro j _ 
        simp only [V5RivalLevelsRAM.entry,d60]
        exact ⟨preserves _ (hRec _ (by omega)),preserves _ (hRec _ (by omega)),
          preserves _ (hRec _ (by omega))⟩
      · intro j hj _
        rw [d50,d62] at hj
        have nd : 0 < J.n := J.hn
        let g : J.Good := ⟨j/J.n,(Nat.div_lt_iff_lt_mul nd).2 (by simpa [Nat.mul_comm] using hj)⟩
        let a' : J.Agent := ⟨j%J.n,Nat.mod_lt _ nd⟩
        have r : g.val*J.n+a'.val = j := by dsimp [g,a']; rw [Nat.mul_comm]; exact Nat.div_add_mod .. 
        have entryEq : V5RivalLevelsRAM.entry v j = RivalRecords.recordCell R a J.n g.val a'.val := by
          simp [V5RivalLevelsRAM.entry,d60,RivalRecords.recordCell,rr,r]
        rw [entryEq]
        obtain ⟨ii,_,_⟩ := packet.records _ a'.isLt _ g.isLt
        have high : ref.index 590 ≤ RivalRecords.recordCell R a J.n g.val a'.val := by simp [RivalRecords.recordCell,rr]
        have kv : V5GridRowsRAM.IndexHeld (RivalRecords.recordCell R a J.n g.val a'.val) := by
          unfold V5GridRowsRAM.IndexHeld; omega
        rw [idx _ kv, initIdx _ (by simp; omega), clipsIF, weightsIF _ (by omega) (by omega) (by omega), ii,rx]
        exact preserves _ (lowPred _ (by have h := a'.isLt; omega) (.inr (by omega)))
    have fKey (g : J.Good) (a' : J.Agent) :
        (V5RivalLevelsRAM.flag v (g.val*J.n+a'.val) ↔ 0 < J.v i g ∧ a' ≠ i ∧ 0 < J.v a' g) ∧
        V5RivalLevelsRAM.leaf false v (g.val*J.n+a'.val) =
          V5GridRowsRAM.key (x a' + c (V5Grid.Solver.Primitive.gain J i a' g)) := by
      refine RivalReadout.recordFields J R a v i (fun j g => c (V5Grid.Solver.Primitive.gain J i j g)) x ?_ ?_ g a'
      · intro j hj g hg
        let pos := RivalRecords.recordCell R a J.n g j
        have big : ref.index 590 ≤ pos := by simp [pos,RivalRecords.recordCell,rr]
        have idxP : V5GridRowsRAM.IndexHeld pos := by unfold V5GridRowsRAM.IndexHeld; omega
        have cell (l : ℕ) : v.data (pos+l) = d.data (pos+l) := by
          calc
            _ = u.data (pos+l) := view _ (hRec _ (by omega)) (by omega) (by omega) (by omega) (by simp; omega)
            _ = f.data (pos+l) := clipsDF _ (by simp; omega)
            _ = d.data (pos+l) := wf _ (by omega) (.inr (by omega))
        have cell₀ : v.data pos = d.data pos := by simpa only [Nat.add_zero] using cell 0
        rw [idx _ idxP, initIdx _ (by simp; omega), clipsIF,
          weightsIF _ (by omega) (by omega) (by omega), cell₀, cell 2]
        exact packet.records j hj g hg
      · refine ⟨d60.trans rr.symm,ra,?_,?_,?_,?_⟩
        · intro g
          change a.data (a.index 384+g.val) = _
          have q := boundVal i.val g.val i.isLt g.isLt
          rw [own,readData _ q.1 q.2,setup.values]
        · intro j g
          have q := boundVal j.val g.val j.isLt g.isLt
          rw [rm,readData _ q.1 q.2,setup.values]
        · intro j g
          change a.data (a.index 382+j.val*J.m+g.val) = _
          have q := boundGain j.val g.val j.isLt g.isLt
          rw [gain,show ref.index 570+i.val*J.n*J.m+j.val*J.m+g.val =
            ref.index 570+(i.val*J.n+j.val)*J.m+g.val by ring, readData _ q.1 q.2,setup.gains]
        · intro j
          have near : ref.index 104+j.val < ref.index 588 := by have h := j.isLt; omega
          rw [rx, view _ (lowPred _ (by omega) (.inr (by omega))) (by omega) (by omega) (by omega)
            (by simp; omega), uKeep _ (by omega) near,point]
    have clipsRead (j : ℕ) (hj : j ∈ ([52,54,56,58,60] : List ℕ)) :
        v.data j = b₀.data j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl <;>
        exact vg _ (lowPred _ (by omega) (.inr (by decide))) (by decide) (by decide) (by decide)
    have low : V5CutoffRAM.ReadKey v 52 54 = V5GridRowsRAM.key (V5GridRowsRAM.lower J c i) := by
      simp [V5CutoffRAM.ReadKey,V5GridRowsRAM.key, clipsRead 52 (by simp),clipsRead 54 (by simp),
        b₀,V5GridRowsRAM.setupState,V5GridRowsRAM.setupWrites,V5GridRowsRAM.Write.effect,pureLo]
    have high : V5CutoffRAM.ReadKey v 56 58 = V5GridRowsRAM.key (V5GridRowsRAM.upper J c i) := by
      simp [V5CutoffRAM.ReadKey,V5GridRowsRAM.key, clipsRead 56 (by simp),clipsRead 58 (by simp),
        b₀,V5GridRowsRAM.setupState,V5GridRowsRAM.setupWrites,V5GridRowsRAM.Write.effect,pureHi]
    have floor : V5RivalLevelsRAM.floor v = V5GridRowsRAM.key (-(3*(C : ℚ)+1)) := by
      simp [V5RivalLevelsRAM.floor,V5GridRowsRAM.key,clipsRead 60 (by simp),
        b₀,V5GridRowsRAM.setupState,V5GridRowsRAM.setupWrites,V5GridRowsRAM.Write.effect,clipsFloor]
    have leafEval (z : ℕ) (hz : z < v.index 50*v.index 62) :
        ∃ j : J.Agent, ∃ g : J.Good, V5RivalLevelsRAM.leafValue v z =
          x j+c (V5Grid.Solver.Primitive.gain J i j g) := by
      rw [d50,d62] at hz
      have nd : 0 < J.n := J.hn
      let g : J.Good := ⟨z/J.n,(Nat.div_lt_iff_lt_mul nd).2 hz⟩
      let j : J.Agent := ⟨z%J.n,Nat.mod_lt _ nd⟩
      refine ⟨j,g,?_⟩
      have r : g.val*J.n+j.val = z := by dsimp [g,j]; rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      have h := (fKey g j).2
      rw [r] at h
      exact congrArg (fun z : V5RivalLevelsRAM.Key => (ofLex z).1) h
    have positives (j : ℕ) (hj : j < v.index 50) : 0 ≤ V5CutoffRAM.weight 2 v j ∧
        ratBits (V5CutoffRAM.weight 2 v j) ≤ V := by
      let g : J.Good := ⟨j, by simpa only [d50] using hj⟩
      exact (weightsAt g) ▸ (setup.weight_width i g)
    refine ⟨⟨rowLayout,factor,(factor ▸ (setup.raw_width i a').1),termCost,
        preserves _ (lowPred _ (by omega) (.inl (by decide))),
        preserves _ (lowPred _ (by omega) (.inl (by decide))),low,high,?_,?_,
        fun j hj => (positives j hj).1, ?_⟩, ?_, ?_⟩
    · rw [floor,low]
      apply (Prod.Lex.toLex_le_toLex).2
      exact Or.inl (by have hn := (setup.short_height (V5Grid.Solver.Primitive.level J i 0)).1
                       unfold V5GridRowsRAM.lower at *
                       linarith [Nat.cast_nonneg (α := ℚ) C])
    · intro z hz _
      obtain ⟨j,g,e⟩ := leafEval z hz
      rw [floor]
      unfold V5RivalLevelsRAM.leaf V5GridRowsRAM.key
      rw [e]
      apply (Prod.Lex.toLex_lt_toLex).2
      exact Or.inl (by
        have h₁ := (xbound j).1
        have h₂ := (setup.short_height (V5Grid.Solver.Primitive.gain J i j g)).1
        linarith [Nat.cast_nonneg (α := ℚ) C])
    · exact V5GridRowsRAM.dense_roster J b phi c x i a' v d50 d58 factor weightsAt
        (fun g gp => RivalReadout.grid_level J c x i v d50 d62 fKey g gp)
    · intro z hz _
      obtain ⟨j,g,e⟩ := leafEval z hz
      rw [e]
      exact (setup.leaf_height (x j) (xbound j).1 (xbound j).2 (xheight j) _).ratBits.trans setup.height_to_width
    · exact V5RivalLevelsRAM.operands_of_width v false V W (by simpa only [d50,d58] using setup.gate_width)
        positives (by rw [factor]; exact (setup.raw_width i a').2)
  have input : V5GridRowsRAM.Input J b phi c x i u :=
    ⟨a138.trans setup.levels,pureHi,fun j t h f g => (tick j t h f g).1⟩
  have rawTerm : ∀ a : V5Grid.Index J.n, u.index 136+a.val ≠ 50 := by
    intro a'
    have h := (levelBound _ setup.levelCosts a').1
    rw [u136]
    omega
  obtain ⟨y, run, outY, yStable⟩ := V5GridRowsRAM.row_run J b phi c x i u P input clipRun.safe_end
    (setup.prefix_width _ (by simp)) rawTerm (fun j t h f g => (tick j t h f g).2)
  have stateDF (r : ℕ) (lo : 64 ≤ r) (hi : r < ref.index 588) :
      y.data r = m.data r := by
    have stable : V5RivalLevelsRAM.Protected b₀ r := stableProtected 0 r (.inr (by omega)) (.inl (by omega))
    exact (yStable.data r ⟨stable,by omega,by omega,by omega⟩).trans
      ((initData r (by simp; omega)).trans (uKeep r lo hi))
  have stateIndex (r : ℕ) (ry : 26 ≤ r) (hw : ¬ headerWrites r) (hr : ¬workspace ref J r) :
      y.index r = m.index r := by
    have ns : ¬StageWrites r := by
      intro h
      apply hw
      refine Or.inr (Or.inl ?_)
      unfold StageWrites at h
      simp at h ⊢
      tauto
    have noCell : ¬RivalRecords.IndexOut R a J.n J.m r := by
      intro h
      exact hr (Or.inr (Or.inr (Or.inr ((newDense r).1 (RivalRecords.indexOut_out h)))))
    have no : r ∉ ([384,382,122,136,394,386,388,390,396,398,400,138,410,412,414,416,418,420,422,
        50,52,54,56,58,60,62,120,134,126] : List ℕ) := fun h => hw (Or.inr (Or.inl h))
    have held : V5GridRowsRAM.IndexHeld r := by
      unfold V5GridRowsRAM.IndexHeld
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      tauto
    have ctxIndex : r ∉ ([50,52,54,56,58,60,62,120,134] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at *
      tauto
    have cpIndex : r ≠ 396 ∧ r ≠ 398 ∧ r ≠ 400 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      tauto
    exact (yStable.index r held).trans ((initIdx r ctxIndex).trans
      ((ui r cpIndex (fun hs => hw (Or.inl hs)) noCell).trans (staged.frame r ns)))
  have stateSmall (r : ℕ) (lo : 26 ≤ r) (hi : r < 600)
      (h : ¬headerWrites r) : y.index r = m.index r := by
    have notWork : ¬workspace ref J r := by unfold workspace; omega
    exact stateIndex r lo h notWork
  have sizeLo (r : ℕ) (hs : L.saved r) : 26 ≤ r := by
    rcases L.savedStable r hs with a|a <;> omega
  have small_not (r : ℕ) (rLow : r < 360 ∨ 380 < r)
      (h : r ∉ ([384,382,122,136,394,386,388,390,396,398,400,138,410,412,414,416,418,420,422,
        50,52,54,56,58,60,62,120,134,126] : List ℕ)) (lo : 26 ≤ r) :
      ¬headerWrites r := by
    rintro (hs | hw | ⟨hc,_⟩)
    · exact outsideIndex r rLow.symm hs
    · exact h hw
    · omega
  have post : Persistent L ref y := by
    refine ⟨(stateSmall 43 (by decide) (by decide) (small_not _ (by decide) (by decide) (by decide))).trans ctx.1,
      (stateSmall 47 (by decide) (by decide) (small_not _ (by decide) (by decide) (by decide))).trans ctx.2.1, ?_, ?_⟩
    · intro r hr
      exact (stateIndex r (sizeLo r hr) (setup.apart r hr).1 (setup.apart r hr).2).trans (ctx.2.2.1 r hr)
    · intro r lo hi
      exact (stateDF r (by rwa [setup.dataLo] at lo) (by omega)).trans (ctx.2.2.2 r lo hi)
  have laterOdd (r : ℕ) (lo : 31 ≤ r) (par : r%2 = 1) : y.index r = m.index r := by
    have notTouched : r ∉ ([50,52,54,56,58,60,62,120,134] : List ℕ) := by simp; omega
    have held : V5GridRowsRAM.IndexHeld r := by unfold V5GridRowsRAM.IndexHeld; omega
    exact (yStable.index r held).trans ((initIdx r notTouched).trans (odd r lo par))
  have heightE (e : V5Trial.Expr J.Agent (V5Grid.Solver.Primitive J)) :
      Height H (e.eval c x) := by
    induction e with
    | leaf l =>
      cases l with
      | mk target p =>
        cases target with
        | none => exact (setup.short_height p).2.2
        | some j => exact setup.leaf_height _ (xbound j).1 (xbound j).2 (xheight j) _
    | min a b ihA ihB =>
      change Height H (min (a.eval c x) (b.eval c x))
      by_cases h : a.eval c x ≤ b.eval c x
      · simpa only [min_eq_left h] using ihA
      · simpa only [min_eq_right (le_of_not_ge h)] using ihB
    | max a b ihA ihB =>
      change Height H (max (a.eval c x) (b.eval c x))
      by_cases h : a.eval c x ≤ b.eval c x
      · simpa only [max_eq_right h] using ihB
      · simpa only [max_eq_left (le_of_not_ge h)] using ihA
  have normalized : Fintype.card (V5Grid.Index J.n) = V5GridLevelsRAM.span J.n := by
    simp [V5GridLevelsRAM.span]
  have assembled := prep.seq (recordsRun.seq ((Fragment.Run.ofBlock weightsRun).seq (clipRun.seq run)))
  refine ⟨y, assembled.mono ?_,post,outY,heightE ((V5Grid.Solver.system J b phi).expr i),
    stateSmall ShortRows.cursor (by decide) (by decide) (small_not _ (by decide) (by decide) (by decide)),
    stateSmall 28 (by decide) (by decide) (small_not _ (by decide) (by decide) (by decide)),
    stateSmall 98 (by decide) (by decide) (small_not _ (by decide) (by decide) (by decide)), ?_, ?_, laterOdd⟩
  · rw [a50,a62,a58,normalized]
    have d : stageClock m = 27+i.val*(4*J.m+4*J.n*J.m+5*J.n+8*V5GridLevelsRAM.span J.n+20)+
        4*V5GridLevelsRAM.span J.n := by
      simp [stageClock,offsets,IndexShift.cost,e,n,k,normalized,cursor]
      ring
    rw [d]
    have h₀ : i.val*(4*J.m+4*J.n*J.m+5*J.n+8*V5GridLevelsRAM.span J.n+20) ≤
        J.n*(4*J.m+4*J.n*J.m+5*J.n+8*V5GridLevelsRAM.span J.n+20) :=
      Nat.mul_le_mul_right _ i.isLt.le
    have h₁ : J.n*(4*J.m+4*J.n*J.m+5*J.n+8*V5GridLevelsRAM.span J.n+20) ≤
        J.n*(J.m*(4*J.n+20)+6*J.n+10*V5GridLevelsRAM.span J.n+60) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_add, Nat.mul_comm J.m (4*J.n)]
      omega
    dsimp only [clock]
    omega
  · intro j
    have h := j.isLt
    exact (stateDF _ (by omega) (by omega)).trans (point j)
  · intro j hj
    have h := i.isLt
    exact stateDF _ (by omega) (by omega)

end EF1FPO.GridCell
