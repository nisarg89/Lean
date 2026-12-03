import EF1FPO.StronglyPolynomial.GridCell

/-! Load a row's rival records and own weights once, independently of its
strict or grid cutoff. Both modes use the same row-major physical layout. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace EF1FPO.DenseRowSetup

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeCallback (Layout Persistent)
open V5NativeGridCodec (WidthPredicate)
open V5RamSize (Height)
open GridCell (Mem recordsPorts StageWrites ReadOnly workspace)

def fragment : Fragment := .seq (.ofBlock GridCell.stage) <|
  .seq (RivalRecords.fragment recordsPorts) (.ofBlock GridCell.weights)

structure Setup (J : Instance) (c : J.Agent → J.Agent → J.Good → ℚ)
    (L : Layout) (ref : Mem) (W : ℕ) : Prop where
  dataLo : L.dataLo = 64
  saved : ∀ r ∈ ([74,76,104,554,556,570,572,574,576,588,590,592,594] : List ℕ), L.saved r
  goods : ref.index 554 = J.m
  agents : ref.index 76 = J.n
  valuations : ReadOnly L (ref.index 556) (J.n*J.m)
  gainCosts : ReadOnly L (ref.index 570) (J.n*J.n*J.m)
  values : ∀ i : J.Agent, ∀ g : J.Good, ref.data (ref.index 556+i.val*J.m+g.val) = J.v i g
  gains : ∀ (i j : J.Agent) (g : J.Good),
    ref.data (ref.index 570+(i.val*J.n+j.val)*J.m+g.val) = c i j g
  zero : ratBits (0:ℚ) ≤ W
  one : ratBits (1:ℚ) ≤ W
  slabs : L.send ≤ ref.index 104 ∧ ref.index 104+J.n ≤ ref.index 588 ∧ 600 ≤ ref.index 588 ∧
    ref.index 588+2*J.m ≤ ref.index 592 ∧ ref.index 592+2*J.m ≤ ref.index 594 ∧
    ref.index 594+2*J.m ≤ ref.index 590 ∧ ref.index 590+6*(J.n*J.m) ≤ L.recv
  recordEven : ref.index 590 % 2 = 0

structure Packet (J : Instance) (c : J.Agent → J.Agent → J.Good → ℚ)
    (x : J.Agent → ℚ) (i : J.Agent) (ref m t : Mem) : Prop where
  stage : ∃ a, GridCell.Staged m a ∧ ∀ r, r ≠ 396 → r ≠ 398 → r ≠ 400 →
    ¬RivalRecords.IndexScratch recordsPorts r → r < ref.index 590 → t.index r = a.index r
  weights : ∀ g : J.Good, t.data (ref.index 588+2*g.val) = J.v i g
  values : ∀ (g : J.Good) (j : J.Agent),
    t.index (ref.index 590+6*(g.val*J.n+j.val)) = ref.index 104+j.val ∧
    t.data (ref.index 590+6*(g.val*J.n+j.val)) = c i j g ∧
    (0 < t.data (ref.index 590+6*(g.val*J.n+j.val)+2) ↔ j ≠ i ∧ 0 < J.v i g ∧ 0 < J.v j g)
  points : ∀ j : J.Agent, t.data (ref.index 104+j.val) = x j
  dataFrame : ∀ r, 64 ≤ r →
    (r < ref.index 588 ∨ ref.index 588+2*J.m ≤ r) →
    (r < ref.index 590 ∨ ref.index 590+6*(J.n*J.m) ≤ r) → t.data r = m.data r
  indexFrame : ∀ r, ¬StageWrites r → r ≠ 396 → r ≠ 398 → r ≠ 400 →
    ¬RivalRecords.IndexScratch recordsPorts r →
    (r%2 = 1 ∨ r < ref.index 590 ∨ ref.index 590+6*(J.n*J.m) ≤ r) → t.index r = m.index r

def clock (n e k : ℕ) : ℕ := 30+n*(e*(4*n+20)+6*n+10*k+60)+20*e+10*k+RivalRecords.count n e

theorem run (J : Instance) (c : J.Agent → J.Agent → J.Good → ℚ)
    (L : Layout) (ref : Mem) (W : ℕ) (setup : Setup J c L ref W)
    (x : J.Agent → ℚ) (i : J.Agent) (m : Mem) (P : ℚ → Prop)
    (width : P = WidthPredicate W) (safe : m.AllData P) (ctx : Persistent L ref m)
    (cursor : m.index ShortRows.cursor = i.val)
    (point : ∀ j : J.Agent, m.data (ref.index 104+j.val) = x j) :
    ∃ t, fragment.Run P m (clock J.n J.m (ref.index 576)) t ∧ Packet J c x i ref m t := by
  have get (r : ℕ) (hr : r ∈ ([74,76,104,554,556,570,572,574,576,588,590,592,594] : List ℕ)) :
      m.index r = ref.index r := ctx.2.2.1 r (setup.saved r hr)
  have n : m.index 76 = J.n := (get 76 (by decide)).trans setup.agents
  have e : m.index 554 = J.m := (get 554 (by decide)).trans setup.goods
  have k := get 576 (by decide)
  obtain ⟨a, prep, staged⟩ := GridCell.stage_run P m safe
  obtain ⟨send,wRoom,wHigh,vRoom,markRoom,recRoom,recvRoom⟩ := setup.slabs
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
    (by rw [width]; exact setup.zero) (by rw [width]; exact setup.one)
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
  have fI (r : ℕ) (h0 : r ≠ 396) (h1 : r ≠ 398) (h2 : r ≠ 400)
      (hs : ¬ RivalRecords.IndexScratch R r) (hr : ¬ RivalRecords.IndexOut R a J.n J.m r) :
      f.index r = a.index r :=
    (weightsIF r h0 h1 h2).trans (packet.indexFrame r hs hr)
  have outB (r : ℕ) (h : r < ref.index 590 ∨ ref.index 590+6*(J.n*J.m) ≤ r) :
      ¬ RivalRecords.Out R a J.n J.m r := fun hs => by
    have := (newDense _).1 hs
    omega
  have dataF (r : ℕ) (lo : 64 ≤ r)
      (hw : r < ref.index 588 ∨ ref.index 588+2*J.m ≤ r)
      (hr : r < ref.index 590 ∨ ref.index 590+6*(J.n*J.m) ≤ r) : f.data r = m.data r :=
    (wf r (by omega) hw).trans ((packet.dataFrame r (by
      change ¬ (10 ≤ r ∧ r ≤ 12); omega) (outB r hr)).trans (congrFun staged.data r))
  have run := prep.seq (recordsRun.seq (Fragment.Run.ofBlock weightsRun))
  refine ⟨f,run.mono ?_,⟨⟨a,staged,?_⟩,fWeight,?_,?_,dataF,?_⟩⟩
  · have d : GridCell.stageClock m =
        27+i.val*(4*J.m+4*J.n*J.m+5*J.n+8*ref.index 576+20)+4*ref.index 576 := by
      simp [GridCell.stageClock,GridCell.offsets,IndexShift.cost,e,n,k,cursor]
      ring
    rw [d]
    have h₀ := Nat.mul_le_mul_right (4*J.m+4*J.n*J.m+5*J.n+8*ref.index 576+20) i.isLt.le
    have h₁ : J.n*(4*J.m+4*J.n*J.m+5*J.n+8*ref.index 576+20) ≤
        J.n*(J.m*(4*J.n+20)+6*J.n+10*ref.index 576+60) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_add,Nat.mul_comm J.m (4*J.n)]
      omega
    dsimp [clock]
    omega
  · intro r h0 h1 h2 hs hr
    exact fI r h0 h1 h2 hs (fun h => outB r (.inl hr) (RivalRecords.indexOut_out h))
  · intro g j
    obtain ⟨ptr,val,fl⟩ := packet.records j.val j.isLt g.val g.isLt
    let r := ref.index 590+6*(g.val*J.n+j.val)
    have atR : RivalRecords.recordCell R a J.n g.val j.val = r := by
      unfold RivalRecords.recordCell
      exact congrArg (·+6*(g.val*J.n+j.val)) rr
    rw [atR] at ptr val fl
    have rl : ref.index 590 ≤ r := by simp [r]
    have left : ref.index 588+2*J.m ≤ r := by omega
    have costIndex : a.index R.gains+j.val*J.m+g.val = ref.index 570+(i.val*J.n+j.val)*J.m+g.val := by
      change a.index 382+j.val*J.m+g.val = _
      rw [gain]
      ring
    have costWidth := boundGain j.val g.val j.isLt g.isLt
    have ownWidth := boundVal i.val g.val i.isLt g.isLt
    have valWidth := boundVal j.val g.val j.isLt g.isLt
    change f.index r = _ ∧ f.data r = _ ∧ (0 < f.data (r+2) ↔ _)
    rw [weightsIF r (by omega) (by omega) (by omega),ptr,rx,
      wf r (by omega) (.inr left),val,costIndex,readData _ costWidth.1 costWidth.2,setup.gains,
      wf (r+2) (by omega) (.inr (by omega)),fl,ra,rm]
    refine ⟨rfl,rfl,?_⟩
    rw [show a.index R.own = ref.index 556+i.val*J.m from own,
      readData _ ownWidth.1 ownWidth.2,readData _ valWidth.1 valWidth.2,setup.values,setup.values]
    have equiv : j.val ≠ i.val ↔ j ≠ i := ⟨fun h eq => h (congrArg Fin.val eq),fun h eq => h (Fin.ext eq)⟩
    simp [equiv]
  · intro j
    have hj := j.isLt
    have lo := setup.valuations.1
    have hi := setup.valuations.2
    exact (dataF _ (by omega) (.inl (by omega)) (.inl (by omega))).trans (point j)
  · intro r hs h0 h1 h2 hr ho
    have no : ¬ RivalRecords.IndexOut R a J.n J.m r := by
      intro h
      rcases ho with odd | out
      · obtain ⟨j,hj,g,hg,eq⟩ := h
        rw [eq,RivalRecords.recordCell,rr] at odd
        have even := setup.recordEven
        omega
      · exact outB r out (RivalRecords.indexOut_out h)
    exact (fI r h0 h1 h2 hr no).trans (staged.frame r hs)

end EF1FPO.DenseRowSetup
