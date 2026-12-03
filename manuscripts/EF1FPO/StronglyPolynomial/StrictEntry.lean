import EF1FPO.StronglyPolynomial.StrictBoot
import EF1FPO.StronglyPolynomial.StrictFactorWidth
import EF1FPO.StronglyPolynomial.RuntimePlacement
import EF1FPO.StronglyPolynomial.FactorPlacement

/-! The strict entry sequence loads its actual inputs and installs the exact
controller workspace, together with the original bracket snapshot. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace EF1FPO.StronglyPolynomial.StrictEntry

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open StrictCall (factors Reachable Mem initializeRecorder bracket)
open RuntimeWorkspace
open V5NativeSearchSetup (Safe)
open NativePrimitiveNames (strictCount strictCases strictIndex)
open V5ParametricBracketRAM (Slot)

def immutableIndex (j : ℕ) : Prop := j=244 ∨ j=246 ∨ (450≤j ∧ j≤484 ∧ j%2=0)

noncomputable def clock (C e n g N M Y : ℕ) : ℕ :=
  let D := dimension false n g
  1+((V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts C e).eval (N+M)+(RuntimeWorkspace.clock false).eval Y)+
    78+FactorLoader.strictClock n g+
    (V5NativeSearchSetup.timePolynomial.eval (D+(2*n+2)+n)+9*V5EllipsoidNativeSearch.limit D (2*n+2)+18)+4

structure Result (J : Instance) (d : V5DecisionAlgorithm.Input J) (i : J.Agent)
    (slot : Option ℕ) (X cap : ℕ) (s anchor loaded launched t : Mem) : Prop where
  placed : Placement false J.n J.m (s.index 46) (s.index 11) (s.index 13) (s.index 45) X anchor anchor
  launch : SolverLaunch.Ready (factorBase (s.index 46) J.n) (dimension false J.n J.m) J.n J.m X
    anchor loaded launched
  initialized : RecordedRivals.External t slot []
  emptyRoot : t.data (t.index 690)=0
  factors : ∀ j : Fin (strictCount J), t.data (factorBase (s.index 46) J.n+j.val)=StrictCall.factors d j
  agent : t.index 550=i.val
  savedOrd : t.index 700=s.index 500
  savedMode : t.index 702=s.index 504
  words : ∀ j<9, t.data (t.index 704+j)=s.data (480+j)
  headers : ∀ p ∈ BracketSpill.slots, t.index p.2=s.index p.1
  stableData : ∀ j, cap<j → j<factorBase (s.index 46) J.n → t.data j=s.data j
  stableIndex : ∀ j, immutableIndex j → t.index j=s.index j
  initIndex : ∀ j, j≠686 → j≠688 → t.index j=launched.index j
  initData : ∀ j, j≠14 → j≠t.index 690 → t.data j=launched.data j

theorem run (J : Instance) (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J) (i : J.Agent)
    (C e N M Y vBits W cap : ℕ) (slot : Option ℕ) (s : Mem)
    (reachable : Reachable J d i N M cap s) (matched : d.Matches f) (safe : Safe W s)
    (box : J.n≤Y ∧ J.m≤Y ∧ s.index 46≤Y ∧ s.index 11≤Y ∧ s.index 13≤Y ∧ s.index 45≤Y ∧
      RAM.polyBound C e (N+M)≤Y)
    (wFactor : 3+2*StrictFactorWidth.heightBound J.n vBits ≤ W)
    (wSetup : V5NativeSearchSetup.quotaWidth (dimension false J.n J.m) (2*J.n+2) ≤ W)
    (small : ∀ j g, ratBits (J.v j g) ≤ vBits)
    (rho : ∀ j, ratBits (d.rho j) ≤ vBits) (phi : ratBits d.phi ≤ vBits) :
    ∃ a b u t, (StrictCall.entry C e).Run (fun x => ratBits x ≤ W) s (clock C e J.n J.m N M Y) t ∧
      Result J d i slot (RAM.polyBound C e (N+M)) cap s a b u t := by
  letI : DecidablePred BracketSpill.saveIndex := by
    intro j
    unfold BracketSpill.saveIndex
    infer_instance
  letI : DecidablePred V5GridGainsRAM.workIndex := by
    intro j
    unfold V5GridGainsRAM.workIndex
    infer_instance
  let P := fun x : ℚ => ratBits x ≤ W
  let n := J.n
  let m := J.m
  let root := s.index 46
  let val := s.index 11
  let rhoBase := s.index 13
  let weight := s.index 45
  let F := factorBase root n
  let D := dimension false n m
  let X := RAM.polyBound C e (N+M)
  have dEq : strictCount J = D := by
    simp [D,n,m,strictCount,NativePrimitiveNames.gainCount,dimension,levelCount]
  have apart : limitCap D n < F := by
    have h := reachable.lowCap
    rw [dEq] at h
    have bound : limitCap D n ≤ cap := h
    have p : cap < root+n := reachable.phiHigh
    change limitCap D n < root+n+1
    omega
  have geoHigh : 1024 ≤ limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout
      V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  have high : 1024 ≤ F := geoHigh.trans apart.le
  have capHigh : 1024 ≤ cap := by
    have h := reachable.lowCap
    rw [dEq] at h
    exact geoHigh.trans h
  let s' := s.putIndex 550 (s.index 246)
  have select : StrictCall.selectAgent.Run P s 1 s' :=
    Fragment.Run.ofBlock (Block.Eval.op_addrCopy s 550 246 safe safe)
  obtain ⟨c,a,allocated,measure,physical⟩ := SolverAllocation.fragment_correct false C e N M n m
    root val rhoBase weight Y W s' select.safe_end
    (by simpa [s'] using reachable.publicRows) (by simpa [s'] using reachable.publicGoods)
    (by simpa [s'] using reachable.rows) (by simpa [s'] using reachable.goods)
    (by simp [s',root]) (by simp [s',val]) (by simp [s',rhoBase]) (by simp [s',weight]) box
  have datA : a.data = s.data := by
    have seed := FactorPlacement.data_eq physical (by
      rw [measure.data]
      exact reachable.phiBackup.trans reachable.phi.symm)
    exact seed.trans measure.data
  have spillBelow : F+2*D+n+n*m < a.index 704 := by
    rw [physical.spill]
    unfold captured scaled costs
    omega
  have captureBelow : a.index 690 < a.index 704 := by rw [physical.capture,physical.spill]; omega
  obtain ⟨b,spillRun,saved⟩ := BracketSpill.save_run a P allocated.safe_end (by omega)
  have preservePort (j : ℕ) (bound : j ∈ RuntimePlacement.headers) : b.index j = a.index j := by
    have fact : RuntimePlacement.headers.all (fun j => decide (¬BracketSpill.saveIndex j))=true := by
      unfold RuntimePlacement.headers BracketSpill.saveIndex BracketSpill.slots
      decide
    exact saved.indexFrame _ (of_decide_eq_true (List.all_eq_true.mp fact j bound))
  have unchanged (j : ℕ) (hj : j≠40) (hb : j < a.index 704) : b.data j = s.data j := by
    exact (saved.dataFrame j hj (.inl hb)).trans (congrFun datA j)
  have floorBelow : root+n < a.index 704 := by unfold F factorBase at spillBelow; omega
  have phys := RuntimePlacement.rebase b physical preservePort
    ((unchanged _ (by have e := reachable.phiHigh; dsimp [root,n]; omega) floorBelow).trans
      (reachable.phiBackup.trans (reachable.phi.symm.trans (unchanged 6 (by decide) (by omega)).symm)))
  have valBelow := (reachable.valueRoom.trans (Nat.le_add_right _ n)).trans
    (show s.index 45+n ≤ s.index 46 from reachable.centersRoom)
  have rhoBelow := (reachable.rhoRoom.trans (Nat.le_add_right _ n)).trans reachable.centersRoom
  have outer : FactorPlacement.Outer J root val rhoBase weight := by
    have h₁ := reachable.valuationsHigh
    have h₂ := reachable.ratiosHigh
    have h₃ := reachable.centersHigh
    have h₄ := reachable.centersRoom
    dsimp [root,val,rhoBase,weight]
    exact ⟨⟨by omega,by omega,by omega,h₃⟩,by omega,by omega,h₄⟩
  have valueData (j : J.Agent) (g : J.Good) :
      b.data (val+j.val*m+g.val)=J.v j g := by
    have ht := V5GridGainsRAM.flatten_lt j.isLt g.isLt
    have hv := reachable.valuationsHigh
    change j.val*m+g.val < n*m at ht
    change cap<val at hv
    have bf : val+n*m ≤ root := outer.valuesBefore
    exact (unchanged _ (by omega) (by omega)).trans (reachable.val j g)
  have rhoData (j : J.Agent) : b.data (rhoBase+j.val)=d.rho j := by
    have ht := j.isLt
    change j.val < n at ht
    have hr := reachable.ratiosHigh
    change cap<rhoBase at hr
    have byEnd : rhoBase+n ≤ root := outer.rootsBefore
    exact (unchanged _ (by omega) (by omega)).trans (reachable.rho j)
  have phiHere : b.data 6=d.phi := (unchanged 6 (by decide) (by omega)).trans reachable.phi
  have rhoPos (j : J.Agent) : 0<d.rho j := Rat.cast_pos.mp (by rw [matched.1]; exact f.rho_pos j)
  obtain ⟨scaledWidth,floorWidth,gainWidth⟩ :=
    StrictFactorWidth.arithmetic J d rhoPos vBits W small rho phi wFactor
  obtain ⟨v,load,lo,hi,gains,dataV,indexV⟩ := FactorLoader.strict_run J d b P
    rhoPos spillRun.safe_end (FactorPlacement.strict_setup J d root val rhoBase weight X b b outer phys
      phiHere valueData rhoData) scaledWidth floorWidth gainWidth
  have fixedAt (j : ℕ) (hScale : ¬ValuationScale.indexScratch j)
      (hFloor : j ∉ ([410,416,418,50,8,6,11,43] : List ℕ))
      (hWork : ¬V5GridGainsRAM.workIndex j) : v.index j=b.index j :=
    indexV j hScale hFloor hWork
  have hPorts (j : ℕ) (hj : j ∈ SolverLaunch.highPorts) : v.index j=b.index j := by
    have fact : SolverLaunch.highPorts.all (fun j => decide
        (¬ValuationScale.indexScratch j ∧
          j ∉ ([410,416,418,50,8,6,11,43] : List ℕ) ∧
          ¬V5GridGainsRAM.workIndex j))=true := by
      unfold SolverLaunch.highPorts ValuationScale.indexScratch V5GridGainsRAM.workIndex
      decide
    obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp fact j hj)
    exact fixedAt j h₀ h₁ h₂
  have start : V5NativeSearchSetup.Inputs D (2*n+2) n 0 F 0 v :=
    ⟨(fixedAt 232 (by decide) (by decide) (by unfold V5GridGainsRAM.workIndex; decide)).trans phys.solver.1,
      (fixedAt 233 (by decide) (by decide) (by unfold V5GridGainsRAM.workIndex; decide)).trans phys.solver.2.1,
      (fixedAt 234 (by decide) (by decide) (by unfold V5GridGainsRAM.workIndex; decide)).trans phys.solver.2.2.1,
      (fixedAt 235 (by decide) (by decide) (by unfold V5GridGainsRAM.workIndex; decide)).trans phys.solver.2.2.2.1,
      (fixedAt 236 (by decide) (by decide) (by unfold V5GridGainsRAM.workIndex; decide)).trans phys.solver.2.2.2.2.1,
      (fixedAt 237 (by decide) (by decide) (by unfold V5GridGainsRAM.workIndex; decide)).trans phys.solver.2.2.2.2.2⟩
  obtain ⟨u,launchRun,launch⟩ := SolverLaunch.fragment_correct false n m root val rhoBase weight X W b b v
    phys hPorts start wSetup load.safe_end apart
  have z : P 0 := floorWidth.one |> fun one => (show ratBits (0:ℚ) ≤ ratBits (1:ℚ) by decide).trans one
  obtain ⟨t,initRun,external,empty,td,ti⟩ := StrictBoot.run u P launchRun.safe_end z slot
  have highI (j : ℕ) (hj : j ∈ SolverLaunch.highPorts) (a : j≠686) (c : j≠688) :
      t.index j=b.index j := (ti _ a c).trans (launch.ports j hj)
  have capture : t.index 690 = captured F D n m := (highI _ (by decide) (by decide) (by decide)).trans phys.capture
  have oldCapture : u.index 690 = captured F D n m := (launch.ports _ (by decide)).trans phys.capture
  have fLimit : F+D ≤ b.index 682 := by
    rw [phys.scaledMat]
    unfold scaled costs
    omega
  have captureFar : F+D ≤ captured F D n m := by unfold captured scaled costs; omega
  have trueD (j : Fin (strictCount J)) : v.data (F+j.val) = factors d j := by
    have hF : b.index 610=F := phys.factors
    have decode (e : V5DecisionSystem.Primitive J) : (NativePrimitiveNames.strictNames J).decode (strictIndex e)=e :=
      (NativePrimitiveNames.strictNames J).decode_index e
    rcases strictCases J j with h|h|⟨i,k,g,h⟩
    · subst j
      simpa [factors,decode,hF] using lo
    · subst j
      simpa [factors,decode,hF] using hi
    · subst j
      simpa [factors,decode,hF,NativePrimitiveNames.strict_gain,V5GridGainsRAM.offset,Nat.add_assoc] using gains i k g
  have factorsT (j : Fin (strictCount J)) : t.data (F+j.val)=factors d j := by
    have lt : j.val < D := j.isLt.trans_le dEq.le
    have low : F+j.val<F+D := by omega
    have memb : F+j.val ∈ stableScalars F D n m := .inr (.inl ⟨by omega,low⟩)
    rw [td _ (by omega) (by rw [oldCapture]; omega),launch.frames _ memb,trueD]
  have fA : ∀ j : Fin 720, j.val < 550 →
      j ∉ (addressPlan false).map Prod.fst → a.index j=c.index j := by
    intro j _ h
    exact physical.index j h
  have noWriteLow (j : Fin 720) (a : j.val=244 ∨ j.val=246 ∨ 450≤j.val ∧ j.val≤507) :
      j ∉ (addressPlan false).map Prod.fst := by
    have proof : ((addressPlan false).map Prod.fst).all (fun p => decide (p.val<238 ∨ 552≤p.val))=true := by decide
    intro hj
    have ordinal := of_decide_eq_true (List.all_eq_true.mp proof _ hj)
    omega
  have before (j : ℕ) (h : j=244 ∨ j=246 ∨ 450≤j ∧ j≤507) : a.index j=s.index j := by
    let k : Fin 720 := ⟨j,by omega⟩
    have f₀ := fA k (by dsimp [k]; omega) (noWriteLow k h)
    have notBudget : k ≠ (684 : Fin 720) := by
      intro e
      have equal : j=684 := congrArg Fin.val e
      omega
    have f₁ := measure.lowFrame k notBudget
    have f₂ : s'.index j=s.index j := by simp [s',show j≠550 by omega]
    exact f₀.trans (f₁.trans f₂)
  have aAgent : a.index 550=i.val := by
    let k : Fin 720 := 550
    exact (physical.index k (by decide)).trans ((measure.lowFrame k (by decide)).trans
      (by simpa [s',k] using reachable.agent))
  have agentT : t.index 550=i.val :=
    (highI _ (by decide) (by decide) (by decide)).trans
      ((saved.indexFrame _ (by unfold BracketSpill.saveIndex; decide)).trans aAgent)
  have slotCopy (p : ℕ×ℕ) (hp : p ∈ BracketSpill.slots) : t.index p.2=s.index p.1 := by
    have ht : p.2 ∈ SolverLaunch.highPorts ∧ p.2≠686 ∧ p.2≠688 ∧ 450≤p.1 ∧ p.1≤507 := by
      simp only [BracketSpill.slots,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (highI _ ht.1 ht.2.1 ht.2.2.1).trans
      ((saved.localIndex p hp).trans (before _ (.inr (.inr ht.2.2.2))))
  have bScale : b.index 682=scaled F D n := phys.scaledMat
  have bF : b.index 610=F := phys.factors
  have spillAt : t.index 704=captured F D n m+1 :=
    (highI _ (by decide) (by decide) (by decide)).trans phys.spill
  have numberD : D=2+n*n*m := by simp [D,dimension,levelCount]
  have stableLow (j : ℕ) (hc : cap<j) (hf : j<F) : t.data j=s.data j := by
    have hcap : limitCap D n ≤ cap := by simpa only [dEq] using reachable.lowCap
    have keep : j∈stableScalars F D n m := .inl ⟨hcap.trans_lt hc,hf⟩
    rw [td j (by omega) (by rw [oldCapture]; omega),launch.frames j keep,
      dataV j (by omega) (Or.inl (by rwa [bF])) (.inl (by rw [bScale]; unfold scaled costs; omega))]
    exact unchanged j (by omega) (by omega)
  have spillT (j : ℕ) (hj : j<9) : t.data (t.index 704+j)=s.data (480+j) := by
    rw [spillAt]
    let k := captured F D n m+1+j
    have kg : captured F D n m+1 ≤ k ∧ k < captured F D n m+10 := by dsimp [k]; omega
    have kh : 32 ≤ k := by dsimp [k]; omega
    have reached : k ≥ b.index 610+2+J.n*J.n*J.m := by
      rw [bF]
      dsimp [n,m] at numberD
      omega
    have afterScale : b.index 682+J.n*J.m ≤ k := by
      rw [bScale]
      dsimp [k,captured,n,m]
      omega
    have keep : k ∈ stableScalars F D n m := .inr (.inr (.inr kg))
    have old : k=a.index 704+j := by dsimp [k]; rw [physical.spill]
    change t.data k = _
    rw [td k (by omega) (by rw [oldCapture]; omega),launch.frames k keep,
      dataV k kh (.inr reached) (.inr afterScale),old,saved.localData j hj,datA]
  have backup (j : ℕ) (lo : 450≤j) (hi : j≤484) : t.index j=s.index j := by
    have us : u.index j=v.index j := launch.protectedIndex j lo (by omega)
    have bv : v.index j=b.index j := fixedAt j
      (by simp [ValuationScale.indexScratch]; omega) (by simp; omega)
      (by unfold V5GridGainsRAM.workIndex; omega)
    have ba : b.index j=a.index j := saved.indexFrame _
      (by simp [BracketSpill.saveIndex,BracketSpill.slots]; omega)
    exact (ti j (by omega) (by omega)).trans (us.trans (bv.trans (ba.trans (before j (.inr (.inr ⟨lo,by omega⟩))))))
  have constIndex (j : ℕ) (held : immutableIndex j) : t.index j=s.index j := by
    rcases held with rfl|rfl|⟨hlo,hhi,_⟩
    · exact (highI _ (by decide) (by decide) (by decide)).trans
        ((saved.indexFrame _ (by unfold BracketSpill.saveIndex; decide)).trans (before _ (.inl rfl)))
    · exact (highI _ (by decide) (by decide) (by decide)).trans
        ((saved.indexFrame _ (by unfold BracketSpill.saveIndex; decide)).trans (before _ (.inr (.inl rfl))))
    exact backup j hlo hhi
  have run := select.seq (allocated.seq ((Fragment.Run.ofBlock spillRun).seq (load.seq (launchRun.seq initRun))))
  refine ⟨b,v,u,t,by simpa only [StrictCall.entry,clock,Nat.add_assoc] using run,
    ⟨phys,launch,external,by rwa [capture,← oldCapture],factorsT,agentT,
      slotCopy _ (by decide : (500,700) ∈ BracketSpill.slots),
      slotCopy _ (by decide : (504,702) ∈ BracketSpill.slots),
      spillT,slotCopy,stableLow,constIndex,ti,?_⟩⟩
  intro j lo hi
  exact td j lo (by simpa only [oldCapture,capture] using hi)

end EF1FPO.StronglyPolynomial.StrictEntry
