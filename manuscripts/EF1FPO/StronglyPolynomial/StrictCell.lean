import EF1FPO.StronglyPolynomial.DenseRowSetup
import EF1FPO.StronglyPolynomial.StrictStage
import EF1FPO.StronglyPolynomial.Trial

/-! Execute a complete strict cell using the common physical row buffers, then
run the instrumented strict search and report its value and positive roots. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace EF1FPO.StrictCell

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5DecisionSystem (Primitive decisionSystem)
open V5RivalLevelsRAM (Mem Layout Safe Ready Protected Key)
open V5RamSize (Height)
open V5NativeGridCodec (WidthPredicate)
open V5NativeCallback (Persistent)

def fragment : Fragment := .seq DenseRowSetup.fragment <|
  .seq StrictStage.fragment RecordedRivals.fragment

def clock (I : Instance) : ℕ :=
  DenseRowSetup.clock I.n I.m 0+(32+4*I.n)+StrictEvaluator.clock I

def volatileIndex (j : ℕ) : Prop :=
  GridCell.StageWrites j ∨ j ∈ ([396,398,400,686,688] : List ℕ) ∨
  RivalRecords.IndexScratch GridCell.recordsPorts j ∨ j ∈ StrictStage.indexWrites

def extraReads : List ℕ := [74,76,82,104,554,558,576,588,590,592,594,686,688,690,700,702,706]

structure Setup (I : Instance) (d : V5DecisionAlgorithm.Input I) (q : ℚ)
    (c : Primitive I → ℚ) (L : V5NativeCallback.Layout) (ref : Mem) (C Hg W : ℕ) : Prop where
  rowsHigh : 1024 ≤ ref.index 588
  dense : DenseRowSetup.Setup I (fun i j g => c (.gain i j g)) L ref W
  read : ∀ j ∈ extraReads, L.saved j
  nClip : ref.index 576 = 0
  qAddr : GridCell.ReadOnly L (ref.index 706) 1
  query : ref.data (ref.index 706) = q
  rhoAddr : GridCell.ReadOnly L (ref.index 558) I.n
  rho : ∀ i : I.Agent, ref.data (ref.index 558+i.val) = d.rho i
  clipAddr : GridCell.ReadOnly L (ref.index 82) 2
  lower : ref.data (ref.index 82) = c .floor
  upper : ref.data (ref.index 82+1) = c .ceiling
  cap : 64 < L.send ∧ ref.data 64 = C
  capRead : GridCell.ReadOnly L (ref.index 690) 1
  clipWidth : ∀ z ∈ ([0,1,C,2*(C : ℚ),3*(C : ℚ),3*(C : ℚ)+1,-(3*(C : ℚ)+1)] : List ℚ),
    ratBits z ≤ W
  gate : V5CutoffRAM.width (3+2*(Hg+Hg)) I.m 1 ≤ W
  valueHeight : ∀ i g, Height Hg (I.v i g)
  rhoHeight : ∀ i, Height Hg (d.rho i)
  queryHeight : Height Hg q
  rootWidth : 3+2*(Hg+(Hg*(I.m+1)+I.m)) ≤ W
  costBound : ∀ p, -(C : ℚ) ≤ c p ∧ c p ≤ C

structure Result (I : Instance) (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I)
    (q : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (slot : Option ℕ)
    (old : List ℚ) (C : ℕ) (ref m u v t : Mem) : Prop where
  installed : V5DecisionRowsRAM.Packet d q c x i u
  sentinel : u.data 60 = -(3*(C : ℚ)+1)
  levels : Ready false u v
  value : t.data 0 = (decisionSystem f (q : ℝ)).eval c x i
  external : RecordedRivals.External t slot (old ++ ThresholdEvents.roots (d.rho i) (StrictEvaluator.masses v) I.m)
  dataFrame : ∀ r, 64 ≤ r → r < ref.index 588 → r ≠ ref.index 690 → t.data r = m.data r
  indexFrame : ∀ r, V5CutoffRAM.Kept r → ¬volatileIndex r →
    (r%2=1 ∨ r < ref.index 590 ∨ ref.index 590+6*(I.n*I.m) ≤ r) → t.index r = m.index r

theorem run (I : Instance) (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I)
    (q : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (slot : Option ℕ) (old : List ℚ)
    (L : V5NativeCallback.Layout) (ref m : Mem) (C Hg W : ℕ)
    (setup : Setup I d q c L ref C Hg W) (hd : d.Matches f) (pos : 0 < q)
    (safe : m.AllData (WidthPredicate W)) (ctx : Persistent L ref m)
    (cursor : m.index ShortRows.cursor = i.val)
    (point : ∀ j : I.Agent, m.data (ref.index 104+j.val) = x j)
    (coord : ∀ j, -(C : ℚ) ≤ x j ∧ x j ≤ C)
    (leafWidth : ∀ (j : I.Agent) (g : I.Good), ratBits (x j+c (.gain i j g)) ≤ W)
    (ordinal : ∀ k, slot=some k → ref.index 700=k)
    (mode : ref.index 702 = if slot.isSome then 1 else 0)
    (ext : RecordedRivals.External m slot old) :
    ∃ u v t, fragment.Run (WidthPredicate W) m (clock I) t ∧ Result I d f q c x i slot old C ref m u v t := by
  let P := WidthPredicate W
  have wHigh := setup.dense.slabs.2.2.1
  have valAfter := setup.dense.slabs.2.2.2.1
  have markAfter := setup.dense.slabs.2.2.2.2.1
  have recAfter := setup.dense.slabs.2.2.2.2.2.1
  have toScaled := setup.dense.slabs.1
  have sendHi := setup.cap.1
  have scaledDone := setup.dense.slabs.2.1
  have read (r : ℕ) (h : r ∈ extraReads) : m.index r = ref.index r :=
    ctx.2.2.1 r (setup.read r h)
  obtain ⟨b,denseRun,rows⟩ := DenseRowSetup.run I (fun i j g => c (.gain i j g)) L ref W
    setup.dense x i m P rfl safe ctx cursor point
  have notRecord (r : ℕ) (h : r < 360 ∨ 380 < r) :
      ¬ RivalRecords.IndexScratch GridCell.recordsPorts r := by
    rintro ⟨j,hj,eq⟩
    change r = 360+2*j at eq
    omega
  have lowIndex (r : ℕ) (hr : r < 1024) (hs : ¬ GridCell.StageWrites r)
      (hm : r ∉ ([396,398,400] : List ℕ)) (hR : r < 360 ∨ 380 < r) : b.index r = m.index r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hm
    have high := setup.rowsHigh
    exact rows.indexFrame r hs hm.1 hm.2.1 hm.2.2 (notRecord r hR) (.inr (.inl (by omega)))
  have bCursor : b.index ShortRows.cursor = i.val :=
    (lowIndex _ (by decide) (by decide) (by decide) (by decide)).trans cursor
  have bRef (r : ℕ) (h : r ∈ extraReads) : b.index r = ref.index r := by
    apply Eq.trans _ (read r h)
    simp only [extraReads,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact lowIndex _ (by decide) (by decide) (by decide) (by decide)
  have bData (j : ℕ) (lo : 64 ≤ j) (hi : j < L.send) : b.data j = ref.data j := by
    exact (rows.dataFrame j lo (.inl (by omega)) (.inl (by omega))).trans
      (ctx.2.2.2 j (by rwa [setup.dense.dataLo]) hi)
  have bCap : b.data 64 = (C : ℚ) := (bData 64 (by decide) setup.cap.1).trans setup.cap.2
  have bQ : b.data (b.index 706) = q := by
    rw [bRef _ (by decide),bData _ setup.qAddr.1 (by have := setup.qAddr.2; omega),setup.query]
  have bRho : b.data (b.index 558+b.index ShortRows.cursor) = d.rho i := by
    rw [bRef _ (by decide),bCursor]
    exact (bData _ (by have := setup.rhoAddr.1; omega)
      (by have := setup.rhoAddr.2; have := i.isLt; omega)).trans (setup.rho i)
  have bLo : b.data (b.index 82) = c .floor := by
    rw [bRef _ (by decide),bData _ setup.clipAddr.1 (by have := setup.clipAddr.2; omega),setup.lower]
  have bHi : b.data (b.index 82+1) = c .ceiling := by
    rw [bRef _ (by decide),bData _ (by have := setup.clipAddr.1; omega)
      (by have := setup.clipAddr.2; omega),setup.upper]
  let B := 3+2*(Hg+Hg)
  have bScale : ratBits (d.rho i*q) ≤ B := (setup.rhoHeight i |>.mul setup.queryHeight).ratBits
  have budget : B ≤ W := by
    have h := setup.gate
    change V5CutoffRAM.width B I.m 1 ≤ W at h
    unfold V5CutoffRAM.width at h
    omega
  obtain ⟨u,stage,stageData⟩ := StrictStage.run b P C q (d.rho i) (c .floor) (c .ceiling)
    denseRun.safe_end ⟨bCap,bQ,by rw [bRef _ (by decide)]; exact setup.qAddr.1,
      bRho,by rw [bRef _ (by decide)]; exact setup.rhoAddr.1,
      by rw [bRef _ (by decide)]; exact setup.clipAddr.1,bLo,bHi,setup.clipWidth,bScale.trans budget⟩
  have fixedI (j : ℕ) (hj : j ∉ StrictStage.indexWrites) : u.index j = b.index j :=
    stageData.indexFrame j hj
  have fixedD (j : ℕ) (lo : 64 ≤ j) : u.data j = b.data j :=
    stageData.dataFrame j (by simp [StrictStage.dataWrites]; omega)
  have n : u.index 62 = I.n := stageData.rivals.trans ((bRef _ (by decide)).trans setup.dense.agents)
  have e : u.index 50 = I.m := stageData.goods.trans ((bRef _ (by decide)).trans setup.dense.goods)
  have val : u.index 52 = ref.index 592 := stageData.values.trans (bRef _ (by decide))
  have mark : u.index 54 = ref.index 594 := stageData.marks.trans (bRef _ (by decide))
  have weights : u.index 56 = ref.index 588 := stageData.weight.trans (bRef _ (by decide))
  have recs : u.index 60 = ref.index 590 := stageData.records.trans (bRef _ (by decide))
  have capture : u.index 690 = ref.index 690 := (fixedI _ (by decide)).trans (bRef _ (by decide))
  have keepLo (j : ℕ) (lo : 64 ≤ j) (lt : j < ref.index 588) : Protected u j := by
    refine ⟨.inr (by omega),?_,?_⟩ <;> intro g hg
    · unfold V5RivalLevelsRAM.valueCell V5CutoffRAM.cell; rw [val]; omega
    · unfold V5RivalLevelsRAM.markCell V5CutoffRAM.cell; rw [mark]; omega
  have beforeValue (j : ℕ) (lo : 64 ≤ j) (lt : j < ref.index 592) : Protected u j := by
    refine ⟨.inr (by omega),?_,?_⟩ <;> intro g hg
    · unfold V5RivalLevelsRAM.valueCell V5CutoffRAM.cell; rw [val]; omega
    · unfold V5RivalLevelsRAM.markCell V5CutoffRAM.cell; rw [mark]; omega
  have afterRecord (j : ℕ) (lo : ref.index 590 ≤ j) : Protected u j := by
    refine ⟨.inr (by omega),?_,?_⟩ <;> intro g hg <;> rw [e] at hg
    · unfold V5RivalLevelsRAM.valueCell V5CutoffRAM.cell; rw [val]; omega
    · unfold V5RivalLevelsRAM.markCell V5CutoffRAM.cell; rw [mark]; omega
  have address (g : I.Good) (j : I.Agent) :
      V5RivalLevelsRAM.entry u (g.val*I.n+j.val) = ref.index 590+6*(g.val*I.n+j.val) := by
    simp [V5RivalLevelsRAM.entry,recs]
  have atRec (g : I.Good) (j : I.Agent) :
      u.index (V5RivalLevelsRAM.entry u (g.val*I.n+j.val)) = ref.index 104+j.val ∧
      u.data (V5RivalLevelsRAM.entry u (g.val*I.n+j.val)) = c (.gain i j g) ∧
      (V5RivalLevelsRAM.flag u (g.val*I.n+j.val) ↔ j ≠ i ∧ 0 < I.v i g ∧ 0 < I.v j g) := by
    obtain ⟨ptr,cost,flag⟩ := rows.values g j
    unfold V5RivalLevelsRAM.flag
    rw [address]
    let r := ref.index 590+6*(g.val*I.n+j.val)
    change u.index r = _ ∧ u.data r = _ ∧ (0 < u.data (r+2) ↔ _)
    have high : ref.index 590 ≤ r := by simp [r]
    rw [fixedI _ (by simp [StrictStage.indexWrites]; omega),
      fixedD _ (by omega),fixedD _ (by omega),ptr,cost,flag]
    simp
  have decompose (j : ℕ) (h : j < u.index 50*u.index 62) :
      ∃ (g : I.Good) (a : I.Agent), j = g.val*I.n+a.val := by
    rw [e,n] at h
    refine ⟨⟨j/I.n,(Nat.div_lt_iff_lt_mul I.hn).2 h⟩,⟨j%I.n,Nat.mod_lt _ I.hn⟩,?_⟩
    change j = j/I.n*I.n+j%I.n
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod j I.n).symm
  have uWeight (g : I.Good) : V5CutoffRAM.weight 2 u g.val = I.v i g := by
    unfold V5CutoffRAM.weight V5CutoffRAM.cell
    rw [weights,fixedD _ (by omega),rows.weights]
  have actual : Layout u := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro g hg; unfold V5RivalLevelsRAM.valueCell V5CutoffRAM.cell; rw [val]; omega
    · intro g hg; unfold V5RivalLevelsRAM.markCell V5CutoffRAM.cell; rw [mark]; omega
    · intro g hg h hh
      rw [e] at hg hh
      unfold V5RivalLevelsRAM.valueCell V5RivalLevelsRAM.markCell V5CutoffRAM.cell
      rw [val,mark]
      omega
    · intro g hg
      rw [e] at hg
      unfold V5CutoffRAM.cell
      rw [weights]
      exact beforeValue _ (by omega) (by omega)
    · intro j hj
      simp only [V5RivalLevelsRAM.entry,recs]
      exact ⟨afterRecord _ (by omega),afterRecord _ (by omega),afterRecord _ (by omega)⟩
    · intro j hj _
      obtain ⟨g,a,rfl⟩ := decompose j hj
      rw [(atRec g a).1]
      exact keepLo _ (by omega) (by have := a.isLt; omega)
  have leaf (g : I.Good) (j : I.Agent) :
      V5RivalLevelsRAM.leafValue u (g.val*I.n+j.val) = x j+c (.gain i j g) := by
    unfold V5RivalLevelsRAM.leafValue
    rw [(atRec g j).1,(atRec g j).2.1,fixedD _ (by omega),rows.points]
  have packet : V5DecisionRowsRAM.Packet d q c x i u := by
    refine ⟨actual,e,n,stageData.exponent,stageData.factor,uWeight,?_,?_,?_,?_⟩
    · unfold V5CutoffRAM.ReadKey
      rw [stageData.lower,stageData.lowerMark]
      rfl
    · unfold V5CutoffRAM.ReadKey
      rw [stageData.upper,stageData.upperMark]
      rfl
    · intro g j
      exact (atRec g j).2.2.trans (by tauto)
    · intro g j
      rw [V5RivalLevelsRAM.leaf,leaf]
      rfl
  have rSafe : Safe P u := by
    refine ⟨stage.safe_end,setup.clipWidth _ (by simp),?_⟩
    intro j hj _
    obtain ⟨g,a,rfl⟩ := decompose j hj
    rw [leaf]
    exact leafWidth a g
  have lower : V5RivalLevelsRAM.floor u ≤ V5CutoffRAM.ReadKey u 52 54 := by
    unfold V5RivalLevelsRAM.floor V5CutoffRAM.ReadKey
    rw [stageData.sentinel,stageData.lower,stageData.lowerMark]
    apply (Prod.Lex.toLex_le_toLex).2
    left
    have h := (setup.costBound .floor).1
    have hc : (0 : ℚ) ≤ C := Nat.cast_nonneg _
    linarith
  have sep : ∀ k < I.m*I.n, V5RivalLevelsRAM.flag u k →
      V5RivalLevelsRAM.floor u < V5RivalLevelsRAM.leaf false u k := by
    intro k hk _
    obtain ⟨g,j,rfl⟩ := decompose k (by simpa only [e,n])
    simp only [V5RivalLevelsRAM.floor,V5RivalLevelsRAM.leaf,Bool.false_eq_true,ite_false,stageData.sentinel,leaf]
    apply Prod.Lex.toLex_lt_toLex.2
    left
    have h := (setup.costBound (.gain i j g)).1
    have hh := (coord j).1
    have hc : (0 : ℚ) ≤ C := Nat.cast_nonneg _
    linarith
  have qRho : 0 < d.rho i := Rat.cast_pos.mp (by rw [hd.1 i]; exact f.rho_pos i)
  have root (v : Mem) (rv : Ready false u v) :
      ∀ j < I.m, 0 < V5CutoffRAM.Trace.totalScore 2 v j →
        ratBits (q / V5CutoffRAM.Trace.totalScore 2 v j) ≤ W := by
    have vI (r : ℕ) (hr : 26 ≤ r) : v.index r = u.index r := rv.frame.2 r (.inr hr)
    have vCount : v.index 50 = I.m := (vI 50 (by decide)).trans e
    have vW (k : ℕ) (hk : k < I.m) : V5CutoffRAM.weight 2 v k = I.v i ⟨k,hk⟩ := by
      have h : Protected u (V5CutoffRAM.cell 2 u 56 k) := actual.weights k (by rwa [e])
      unfold V5CutoffRAM.weight at *
      rw [show V5CutoffRAM.cell 2 v 56 k = V5CutoffRAM.cell 2 u 56 k by
        simp [V5CutoffRAM.cell,vI 56 (by decide)],rv.frame.1 _ h]
      exact uWeight ⟨k,hk⟩
    have vFactor : v.data 50 = d.rho i*q := by
      apply Eq.trans (rv.frame.1 _ _) packet.scale
      refine ⟨.inr (by decide),?_,?_⟩ <;> intro g hg
      · have := actual.values g hg; omega
      · have := actual.marks g hg; omega
    intro j hj positive
    let mass := StrictEvaluator.masses v j
    have height : Height (Hg*(I.m+1)+I.m) mass := by
      unfold mass StrictEvaluator.masses V5CutoffRAM.total
      rw [vCount]
      simpa only [Finset.card_range] using
        (V5RamSize.height_sum_nonneg (Finset.range I.m)
          (fun a => if V5CutoffRAM.key 2 v a ≤ V5CutoffRAM.key 2 v j then V5CutoffRAM.weight 2 v a else 0)
          (L := Hg) (by
            intro a ha
            have ah := Finset.mem_range.mp ha
            by_cases ord : V5CutoffRAM.key 2 v a ≤ V5CutoffRAM.key 2 v j
            · rw [if_pos ord,vW _ ah]
              exact ⟨I.nonneg _ _,setup.valueHeight _ _⟩
            · rw [if_neg ord]
              exact ⟨le_rfl,⟨by simp,by simpa using Nat.one_le_two_pow⟩⟩))
    have score : V5CutoffRAM.Trace.totalScore 2 v j = d.rho i*q*mass := by
      simp [V5CutoffRAM.Trace.totalScore,V5CutoffRAM.score,V5CutoffRAM.power,vFactor,mass,StrictEvaluator.masses]
    rw [score] at positive ⊢
    have massPos : 0 < mass := (mul_pos_iff_of_pos_left (mul_pos qRho pos)).mp positive
    rw [(V5StrictRecorder.strict_root q (d.rho i) mass pos qRho massPos).1]
    exact (((setup.rhoHeight i).mul height).inv.ratBits).trans setup.rootWidth
  have slotMode : V5ParametricBracketRAM.Slot V5CutoffRAM.Trace.recorder.bracket u slot := by
    have test := mode
    cases slot with
    | none =>
      change u.index 23 = 0
      exact stageData.mode.trans ((bRef _ (by decide)).trans test)
    | some k =>
      change u.index 23 = 1 ∧ u.index 19 = k
      exact ⟨stageData.mode.trans ((bRef _ (by decide)).trans test),
        stageData.ordinal.trans ((bRef _ (by decide)).trans (ordinal k rfl))⟩
  have extCopy : RecordedRivals.External u slot old := by
    obtain ⟨ct,found⟩ := ext
    refine ⟨?_,?_⟩
    · rw [fixedI 686 (by decide),lowIndex _ (by decide) (by decide) (by decide) (by decide),ct]
    · have fr : u.index 688 = m.index 688 :=
        (fixedI _ (by decide)).trans (lowIndex _ (by decide) (by decide) (by decide) (by decide))
      have cd : u.data (u.index 690) = m.data (m.index 690) := by
        rw [capture,read _ (by decide),fixedD _ setup.capRead.1,
          rows.dataFrame _ setup.capRead.1 (.inl (by have := setup.capRead.2; omega))
            (.inl (by have := setup.capRead.2; omega))]
      cases hr : V5StrictRecorder.rootAt old slot with
      | none => simpa [hr,fr] using found
      | some r => simpa [hr,fr,cd] using found
  have captureLo := setup.capRead.1
  have captureHi : ref.index 690 < ref.index 588 := by have := setup.capRead.2; omega
  obtain ⟨v,t,run,level,value,frame,events⟩ := StrictEvaluator.run d f q c x i u slot old B W hd pos
    ⟨packet,rSafe,setup.gate,fun g => ((setup.valueHeight i g).mono (by omega : Hg ≤ Hg+Hg)).ratBits,
      bScale,stageData.query,stageData.zero,slotMode,extCopy,by rw [capture]; exact keepLo _ captureLo captureHi,
      by rwa [capture],root,lower,sep⟩
  refine ⟨u,v,t,(denseRun.seq (stage.seq run)).mono ?_,⟨packet,stageData.sentinel,level,value,events,?_,?_⟩⟩
  · rw [setup.nClip,bCursor]
    unfold clock
    have le := i.isLt.le
    omega
  · intro r lo hi ne
    exact (frame.1 _ (keepLo r lo hi) (by rwa [capture])).trans
      ((fixedD _ lo).trans (rows.dataFrame _ lo (.inl hi) (.inl (by omega))))
  · intro r kept h out
    have hs (wrong : GridCell.StageWrites r) : False := h (.inl wrong)
    have hl (wrong : r ∈ ([396,398,400,686,688] : List ℕ)) : False := h (.inr (.inl wrong))
    have hr (wrong : RivalRecords.IndexScratch GridCell.recordsPorts r) : False := h (.inr (.inr (.inl wrong)))
    exact (frame.2 r kept (by intro z; apply hl; simp [z]) (by intro z; apply hl; simp [z])).trans
      ((fixedI r (fun z => h (.inr (.inr (.inr z))))).trans
      (rows.indexFrame r hs (by intro z; apply hl; simp [z])
        (by intro z; apply hl; simp [z]) (by intro z; apply hl; simp [z]) hr out))

end EF1FPO.StrictCell
