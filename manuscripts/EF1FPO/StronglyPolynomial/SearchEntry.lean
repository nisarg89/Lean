import EF1FPO.StronglyPolynomial.SearchArena
import EF1FPO.StronglyPolynomial.ReplayRewire

/-! Native solver entry, including the conservative arena and even aliases for
ports used after the bit controller. It composes the audited numerical setup
and widening with an address-only header. -/

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open EF1FPO.V5NativeSearchSetup

namespace EF1FPO.StronglyPolynomial.SearchEntry

def aliasOps : List Boot.AddressOp :=
  [.copy 610 236,.copy 666 141,.copy 612 142,.copy 614 143,
   .copy 600 144,.copy 602 145,.copy 616 146,.copy 618 147,
   .copy 660 221,.copy 662 222,.copy 664 227,.copy 668 140]

def aliasWritten (i : ℕ) : Prop := i ∈ ([610,666,612,614,600,602,616,618,660,662,664,668] : List ℕ)

private instance aliasDecidable (i : ℕ) : Decidable (aliasWritten i) := by unfold aliasWritten; infer_instance

def fragment : Fragment := V5NativeSearchSetup.fragment.seq <|
  SearchArena.fragment.seq (.ofBlock (Boot.program aliasOps))

def stableData (F D : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {j | F ≤ j ∧ j < F+D}

structure Aliases (D n F : ℕ) (m : Mem) : Prop where
  factor : m.index 610=F
  primitive : m.index 666=V5NativeSearchSetup.primitive F D
  left : m.index 612=dir F D n false
  right : m.index 614=dir F D n true
  headerLeft : m.index 600=hdr F D n false 0
  headerRight : m.index 602=hdr F D n true 0
  rowLeft : m.index 616=head F D n false 0
  rowRight : m.index 618=head F D n true 0
  primEnd : m.index 660=F+2*D
  leftEnd : m.index 662=dir F D n false+n
  rightEnd : m.index 664=dir F D n true+n
  output : m.index 668=outputBase F D

structure Ready (D M n F p : ℕ) (S I : Set ℕ) (m t : Mem) : Prop where
  work : V5EllipsoidNativeSearch.Work D M (layout D) (base D M n (V5EllipsoidNativeSearch.limit D M))
    (cap D M n (V5EllipsoidNativeSearch.limit D M)) (stableData F D S) I
  step : V5EllipsoidStepRAM.Addresses D M 0 (layout D) t
  quota : t.index 85=V5EllipsoidNativeSearch.horizon D M
  ordinary : Descriptors D n F p t
  aliases : Aliases D n F t
  baseReg : t.index 69=base D M n (V5EllipsoidNativeSearch.limit D M)
  capReg : t.index 71=cap D M n (V5EllipsoidNativeSearch.limit D M)
  agents : t.index 76=n
  raw : t.index 236=F
  data : ∀ i ∈ stableData F D S, t.data i=m.data i
  index : ∀ i, ¬indexWritten D n F i → ¬aliasWritten i → t.index i=m.index i

instance : fragment.FixedAccess := by unfold fragment; infer_instance

set_option maxHeartbeats 1500000 in
theorem fragment_correct (D M n F p W : ℕ) (S I : Set ℕ) (m : Mem)
    (dim : 2 ≤ D) (nonempty : 1 ≤ M) (entry : Inputs D M n 0 F p m)
    (wide : quotaWidth D M ≤ W) (safe : Safe W m)
    (apart : cap D M n (V5EllipsoidNativeSearch.limit D M) < F)
    (high : ∀ i ∈ S, cap D M n (V5EllipsoidNativeSearch.limit D M) < i)
    (held : ∀ i ∈ I, V5EllipsoidNativeSearch.SlotStable i) :
    ∃ t, fragment.Run (fun q : ℚ => ratBits q ≤ W) m
      (timePolynomial.eval (D+M+n)+9*V5EllipsoidNativeSearch.limit D M+14) t ∧
      Ready D M n F p S I m t := by
  let K := V5EllipsoidNativeSearch.limit D M
  have cap0 : cap D M n 0 ≤ cap D M n K := by
    unfold cap base V5EllipsoidSqrtBounds.gridExponent
    omega
  have room0 := cap0.trans_lt apart
  obtain ⟨a,setup,aSchedule,aDesc,aData,_,aFrame⟩ :=
    setup_correct D M n 0 F p W m dim nonempty entry room0 safe wide
  obtain ⟨b,reserve,bBase,bCap,bData,bFrame⟩ :=
    SearchArena.widen_correct D M n W a setup.safe_end aSchedule.limitReg aSchedule.baseReg aSchedule.capReg
  let t := Boot.applyOps aliasOps b
  have stage : Block.Eval (Safe W) (Boot.program aliasOps) b 12 t :=
    Boot.ops_spec (fun q : ℚ => ratBits q ≤ W) aliasOps b reserve.safe_end
  have holdAlias (i : ℕ) (h : ¬aliasWritten i) : t.index i = b.index i := by
    have nz : i ≠ 610 ∧ i ≠ 666 ∧ i ≠ 612 ∧ i ≠ 614 ∧ i ≠ 600 ∧ i ≠ 602 ∧ i ≠ 616 ∧ i ≠ 618 ∧
        i ≠ 660 ∧ i ≠ 662 ∧ i ≠ 664 ∧ i ≠ 668 := by simpa [aliasWritten] using h
    obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩ := nz
    simp [t,aliasOps,Boot.applyOps,Boot.AddressOp.apply,ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl]
  have eq (i : ℕ) (h69 : i ≠ 69) (h71 : i ≠ 71) (h190 : i ≠ 190) (h : ¬aliasWritten i) :
      t.index i = a.index i := (holdAlias i h).trans (bFrame i h69 h71 h190)
  have C0 : 1024 ≤ (layout D).a := by simp [layout,matrixOrigin]
  have Fwide : 1024 ≤ F := by
    have h : (layout D).a ≤ cap D M n K := by unfold cap base layout; dsimp; omega
    exact C0.trans (h.trans apart.le)
  have g (i : ℕ) (hi : 1024 ≤ i) : t.index i = a.index i := by
    apply eq i (by omega) (by omega) (by omega)
    simp only [aliasWritten,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have fPtr : a.index 236 = F := by
    have safeIndex : ¬indexWritten D n F 236 := by unfold indexWritten; omega
    exact (aFrame 236 safeIndex).trans entry.2.2.2.2.1
  have stableSetup (i : ℕ) (h : i ∈ ([140,141,142,143,144,145,146,147,221,222,227,236] : List ℕ)) :
      b.index i = a.index i := by
    apply bFrame i <;> simp at h <;> omega
  have aliases : Aliases D n F t := by
    constructor <;>
      simp [t,aliasOps,Boot.applyOps,Boot.AddressOp.apply,
        stableSetup 236 (by decide),stableSetup 140 (by decide),stableSetup 141 (by decide),
        stableSetup 142 (by decide),stableSetup 143 (by decide),stableSetup 144 (by decide),
        stableSetup 145 (by decide),stableSetup 146 (by decide),stableSetup 147 (by decide),
        stableSetup 221 (by decide),stableSetup 222 (by decide),stableSetup 227 (by decide),
        fPtr,aDesc.result,aDesc.primitiveBase,aDesc.leftBase,aDesc.rightBase,aDesc.primitiveEnd,aDesc.leftEnd,aDesc.rightEnd,
        aDesc.leftHeader,aDesc.rightHeader,aDesc.leftHead,aDesc.rightHead]
      <;> try omega
  have step : V5EllipsoidStepRAM.Addresses D M 0 (layout D) t := by
    simpa only [V5EllipsoidStepRAM.Addresses,eq 0 (by decide) (by decide) (by decide) (by decide),
      eq 3 (by decide) (by decide) (by decide) (by decide),eq 4 (by decide) (by decide) (by decide) (by decide),
      eq 5 (by decide) (by decide) (by decide) (by decide),eq 6 (by decide) (by decide) (by decide) (by decide),
      eq 7 (by decide) (by decide) (by decide) (by decide),eq 8 (by decide) (by decide) (by decide) (by decide),
      eq 40 (by decide) (by decide) (by decide) (by decide),eq 41 (by decide) (by decide) (by decide) (by decide),
      eq 42 (by decide) (by decide) (by decide) (by decide),eq 43 (by decide) (by decide) (by decide) (by decide),
      eq 44 (by decide) (by decide) (by decide) (by decide)] using aSchedule.step
  have desc : Descriptors D n F p t := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (eq 80 (by decide) (by decide) (by decide) (by decide)).trans aDesc.precision
    · exact (eq 82 (by decide) (by decide) (by decide) (by decide)).trans aDesc.costs
    · exact (eq 140 (by decide) (by decide) (by decide) (by decide)).trans aDesc.result
    · exact (eq 141 (by decide) (by decide) (by decide) (by decide)).trans aDesc.primitiveBase
    · exact (eq 142 (by decide) (by decide) (by decide) (by decide)).trans aDesc.leftBase
    · exact (eq 143 (by decide) (by decide) (by decide) (by decide)).trans aDesc.rightBase
    · exact (eq 144 (by decide) (by decide) (by decide) (by decide)).trans aDesc.leftHeader
    · exact (eq 145 (by decide) (by decide) (by decide) (by decide)).trans aDesc.rightHeader
    · exact (eq 146 (by decide) (by decide) (by decide) (by decide)).trans aDesc.leftHead
    · exact (eq 147 (by decide) (by decide) (by decide) (by decide)).trans aDesc.rightHead
    · exact (eq 221 (by decide) (by decide) (by decide) (by decide)).trans aDesc.primitiveEnd
    · exact (eq 222 (by decide) (by decide) (by decide) (by decide)).trans aDesc.leftEnd
    · exact (eq 227 (by decide) (by decide) (by decide) (by decide)).trans aDesc.rightEnd
    · intro i hi; exact (g _ (by unfold primitive; omega)).trans (aDesc.names i hi)
    · intro i hi; exact (g _ (by unfold factor; omega)).trans (aDesc.signedHop i hi)
    · intro i hi; exact (g _ (by omega)).trans (aDesc.centerHop i hi)
    · intro side i hi; exact (g _ (by unfold dir; omega)).trans (aDesc.directory side i hi)
    · intro side i hi; exact (g _ (by unfold hdr; omega)).trans (aDesc.heads side i hi)
    · intro side i hi; exact (g _ (by unfold hdr; omega)).trans (aDesc.empty side i hi)
  have preserved (i : ℕ) (hi : i ∈ stableData F D S) : cap D M n K < i := by
    rcases hi with hs|hs
    · exact high i hs
    · exact apart.trans_le hs.1
  have work : V5EllipsoidNativeSearch.Work D M (layout D) (base D M n K) (cap D M n K)
      (stableData F D S) I := by
    refine ⟨?_,?_,?_,?_,preserved,held⟩
    · simp [V5EllipsoidMatrix.Layout.Valid,layout,matrixOrigin]
    · change 40 ≤ matrixOrigin
      decide
    · unfold cap base; omega
    · unfold cap
      have halo : max V5EllipsoidStepRAM.step.localBudget (base D M n K) ≤
          base D M n K+V5EllipsoidStepRAM.step.localBudget := max_le (by omega) (by omega)
      omega
  have clock := setup.seq (reserve.seq (Fragment.Run.ofBlock stage))
  refine ⟨t,clock.mono (by simp; omega),work,step,?_,desc,aliases,?_,?_,?_,?_,?_,?_⟩
  · exact (eq 85 (by decide) (by decide) (by decide) (by decide)).trans aSchedule.quota
  · exact (holdAlias 69 (by decide)).trans bBase
  · exact (holdAlias 71 (by decide)).trans bCap
  · exact (eq 76 (by decide) (by decide) (by decide) (by decide)).trans aSchedule.agents
  · exact (eq 236 (by decide) (by decide) (by decide) (by decide)).trans fPtr
  · intro i hi
    have highI : 1024 < i := by
      have l : 1024 ≤ cap D M n K := by unfold cap base layout matrixOrigin; dsimp; omega
      exact l.trans_lt (preserved i hi)
    have out : ¬scalarWritten i := by unfold scalarWritten; omega
    exact (congrFun (Boot.ops_data aliasOps b) i).trans ((congrFun bData i).trans (aData i out))
  · intro i hi ha
    have hg : 232 ≤ i := by by_contra h; exact hi (.inl (by omega))
    exact (eq i (by omega) (by omega) (by omega) ha).trans (aFrame i hi)

end EF1FPO.StronglyPolynomial.SearchEntry
