import EF1FPO.StronglyPolynomial.StrictEntry
import EF1FPO.StronglyPolynomial.StrictRound
import EF1FPO.StronglyPolynomial.StrictVerdict
import EF1FPO.StronglyPolynomial.StrictFactorHeight

/-! The complete native strict call with explicit operation and scalar budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 5000
namespace EF1FPO.StronglyPolynomial.StrictSolve

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open NativePrimitiveNames (strictCount strictNames strictIndex)
open V5RamSize (Height)
open V5NativeSearchSetup (layout factor outputBase)
open V5NativeShortQuery (capM Hit)
open V5TightPathsRAM.Reader (roster)
open V5ParametricBracketRAM (Safe Slot oracleData oracleIndex localData localIndex)
open StrictCall (Mem bracket Reachable Result scratch factors accepts)
open StrictLoop (src RecorderAt)
open RuntimeWorkspace
open V5ReplayPairRAM.TrialReplay (searchBase)
open V5ReplayPairRAM.TrialReplay.Layout (outputPorts tape)

abbrev factorBits (J : Instance) (V : ℕ) := 3+2*StrictFactorWidth.heightBound J.n V

structure Limits (J : Instance) (C e N M X Y V Hg B H W T point : ℕ) (s : Mem) : Prop where
  setup : J.n≤Y ∧ J.m≤Y ∧ s.index 46≤Y ∧ s.index 11≤Y ∧ s.index 13≤Y ∧ s.index 45≤Y ∧ RAM.polyBound C e (N+M)≤Y
  factorWidth : factorBits J V ≤ W
  quotaWidth : V5NativeSearchSetup.quotaWidth (strictCount J) (capM J.n) ≤ W
  searchWidth : V5EllipsoidNativeSearch.widthCap (strictCount J) (capM J.n) ≤ W
  gate : V5CutoffRAM.width (3+2*(Hg+Hg)) J.m 1 ≤ W
  capture : 3+2*(Hg+(Hg*(J.m+1)+J.m)) ≤ W
  rootHeight : V≤Hg
  replay : ∀ k < V5EllipsoidNativeSearch.horizon (strictCount J) (capM J.n),
      V5ReplayPairRAM.TrialReplay.pairWidth J.n (strictCount J) k (StrictFactorWidth.heightBound J.n V) ≤ W
  products : V5ExactPathProductsRAM.width (factorBits J V) J.n ≤ W
  square : 3+2*(2*(StrictFactorWidth.heightBound J.n V*J.n)) ≤ W
  rounds : StrictRound.Limits J (RAM.polyBound C e (N+M)) X V B H W point
  clocks : StrictEntry.clock C e J.n J.m N M Y+
    (V5EllipsoidNativeSearch.cost (strictCount J) (capM J.n)
      (StrictRound.clock J.n (strictCount J) (RAM.polyBound C e (N+M)) point)+
      RAM.polyBound 26 2 (J.n+strictCount J))+(4*J.n+88) ≤ T

theorem run (J : Instance) (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J)
    (matched : d.Matches f) (i : J.Agent) (N M C e X Y V Hg B H W cap T point : ℕ)
    (q : ℚ) (slot : Option ℕ) (s : Mem) (reachable : Reachable J d i N M cap s)
    (valWidth : ∀ j g, ratBits (J.v j g) ≤ V) (rhoWidth : ∀ j, ratBits (d.rho j) ≤ V)
    (phiWidth : ratBits d.phi ≤ V) (capHigh : 512≤cap) (pos : 0<q) (wq : Height Hg q)
    (query : s.data bracket.query=q) (mode : Slot bracket s slot) (safe : Safe W s)
    (limits : Limits J C e N M X Y V Hg B H W T point s) :
    ∃ t verdict hist, (StrictCall.fragment C e).Run (fun z => ratBits z≤W) s T t ∧
      Result matched i q slot B H cap s t verdict hist := by
  let n := J.n
  let m := J.m
  let D := strictCount J
  let F := factorBase (s.index 46) n
  let Xw := RAM.polyBound C e (N+M)
  let Cw := captured F D n m
  let S := stableScalars F D n m
  let I := stableIndices
  let SG := S ∪ {Cw}
  let IG := I ∪ ({686,688} : Set ℕ)
  let r := factors d
  let G := StrictPlan.G f q
  let src' := src f q
  let R := roster n D
  let geo := layout D
  let cap' := limitCap D n
  let base := searchBase D n
  let tape' := tape n D F
  let leaf := StrictFactorWidth.heightBound n V
  let row := StrictCall.shortTrial ExactController.program ExactController.coefficient ExactController.degree
  have hcap : cap' ≤ cap := reachable.lowCap
  have standard : 1024≤cap' := by
    unfold cap' limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base layout V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  have gap : cap < F := by
    have h : cap < s.index 46+n := reachable.phiHigh
    unfold F factorBase
    omega
  have apart : cap'<F := hcap.trans_lt gap
  have large : 1024≤F := standard.trans apart.le
  have dim : 2≤D := by unfold D strictCount; omega
  have above : F ≤ Cw := by unfold Cw captured RuntimeWorkspace.scaled RuntimeWorkspace.costs; omega
  have cNot : Cw ∉ S := by
    have b : F+D≤Cw := by unfold Cw captured RuntimeWorkspace.scaled RuntimeWorkspace.costs; omega
    intro hs
    change (cap'<Cw ∧ Cw<F) ∨ (F≤Cw ∧ Cw<F+D) ∨
      (RuntimeWorkspace.scaled F D n≤Cw ∧ Cw<Cw) ∨ (Cw+1≤Cw ∧ Cw<Cw+10) at hs
    omega
  have positive (e : Fin D) : 0<r e := V5DecisionAlgorithm.factors_pos _ _
  have hv (j g) : Height V (J.v j g) := V5RamSize.height_of_ratBits (valWidth j g)
  have hr (j) : Height V (d.rho j) := V5RamSize.height_of_ratBits (rhoWidth j)
  have hp := V5RamSize.height_of_ratBits phiWidth
  have leafHeight (j : Fin D) : Height leaf (r j) := StrictFactorHeight.factors_height J d V hv hr hp j
  have hSetup : V5NativeSearchSetup.quotaWidth (RuntimeWorkspace.dimension false J.n J.m) (2*J.n+2)≤W := by
    rw [StrictRowEntry.dimension]
    exact limits.quotaWidth
  obtain ⟨a,b,u,t,enter,h⟩ := StrictEntry.run J d f i C e N M Y V W cap slot s reachable matched safe limits.setup
    limits.factorWidth hSetup valWidth rhoWidth phiWidth
  have launch : SolverLaunch.Ready F D n m Xw a b u := by simpa only [StrictRowEntry.dimension J] using h.launch
  have hProof : cap'<Cw := apart.trans_le above
  have uptr : u.index 690=Cw := (launch.ports 690 (by decide)).trans (by
    simpa only [StrictRowEntry.dimension J] using h.placed.capture)
  have tptr : t.index 690=Cw := (h.initIndex 690 (by decide) (by decide)).trans uptr
  have boot : SolverResidence.Resident F D n m u t := by
    constructor
    · intro j hj
      have upper := (RuntimeWorkspace.stability (m:=m) apart).1 _ hj
      have notCap : j≠t.index 690 := by rw [tptr]; exact ne_of_mem_of_not_mem hj cNot
      exact h.initData j (by omega) notCap
    · intro j hj
      have hj : j ∈ stableIndexList := hj
      exact h.initIndex j (ne_of_mem_of_not_mem hj (by decide)) (ne_of_mem_of_not_mem hj (by decide))
  have entry : V5EllipsoidStepRAM.Addresses D (capM n) 0 geo t := by
    simpa only [V5EllipsoidStepRAM.Addresses,h.initIndex 0 (by decide) (by decide),
      h.initIndex 3 (by decide) (by decide),h.initIndex 4 (by decide) (by decide),
      h.initIndex 5 (by decide) (by decide),h.initIndex 6 (by decide) (by decide),
      h.initIndex 7 (by decide) (by decide),h.initIndex 8 (by decide) (by decide),
      h.initIndex 40 (by decide) (by decide),h.initIndex 41 (by decide) (by decide),
      h.initIndex 42 (by decide) (by decide),h.initIndex 43 (by decide) (by decide),
      h.initIndex 44 (by decide) (by decide)] using launch.step
  have quota : t.index V5EllipsoidNativeSearch.ports.quota=V5EllipsoidNativeSearch.horizon D (capM n) :=
    (h.initIndex 85 (by decide) (by decide)).trans launch.quota
  have values (j : Fin D) : u.data (F+j.val)=r j := by
    have keep : F+j.val∈S := .inr (.inl ⟨Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt _⟩)
    exact (boot.scalar _ keep).symm.trans (h.factors j)
  have valsHigh : cap'<s.index 11 := hcap.trans_lt reachable.valuationsHigh
  have rhoHigh : cap'<s.index 13 := hcap.trans_lt reachable.ratiosHigh
  have valBelow : s.index 11+n*m≤F := by
    have x := reachable.valueRoom
    have y := reachable.centersRoom
    change s.index 11+n*m≤ s.index 45 at x
    change s.index 45+n≤ s.index 46 at y
    unfold F factorBase
    omega
  have rBelow : s.index 13+n≤F := by
    have x := reachable.rhoRoom
    have y := reachable.centersRoom
    change s.index 13+n≤ s.index 45 at x
    change s.index 45+n≤ s.index 46 at y
    unfold F factorBase
    omega
  have qAt : u.index 706=u.index 704+5 := by
    rw [launch.ports 706 (by decide),launch.ports 704 (by decide),h.placed.query,h.placed.spill]
  have spillAt : u.index 704=Cw+1 := (launch.ports 704 (by decide)).trans
    (by simpa only [StrictRowEntry.dimension J] using h.placed.spill)
  have keepWord (j : ℕ) (hj : j<9) : u.index 704+j ∈ S := by
    rw [spillAt]
    exact .inr (.inr (.inr (by omega)))
  have oldWords (j : ℕ) (hj : j<9) : u.data (u.index 704+j)=s.data (480+j) := by
    have hAt : t.index 704=u.index 704 := h.initIndex _ (by decide) (by decide)
    rw [←(boot.scalar _ (keepWord j hj)),←hAt]
    exact h.words j hj
  have rowInput : StrictRowEntry.Input J d q slot (s.index 11) (s.index 13) F Hg W u := by
    refine ⟨?_,?_,?_,fun j g => (hv j g).mono limits.rootHeight,fun j => (hr j).mono limits.rootHeight,
      wq,limits.gate,limits.capture,?_,?_⟩
    · intro j g
      have ll : j.val*m+g.val<n*m := V5GridGainsRAM.flatten_lt j.isLt g.isLt
      have high : cap<s.index 11 := reachable.valuationsHigh
      have lo : cap<s.index 11+j.val*m+g.val := by omega
      have hi : s.index 11+j.val*m+g.val<F := by omega
      exact (boot.scalar _ (.inl ⟨hcap.trans_lt lo,hi⟩)).symm.trans ((h.stableData _ lo hi).trans (reachable.val j g))
    · intro j
      have l : j.val<n := j.isLt
      have hi : s.index 13+j.val<F := by omega
      have lo : cap<s.index 13+j.val := reachable.ratiosHigh.trans_le (Nat.le_add_right _ _)
      exact (boot.scalar _ (.inl ⟨hcap.trans_lt lo,hi⟩)).symm.trans ((h.stableData _ lo hi).trans (reachable.rho j))
    · rw [qAt,oldWords 5 (by decide)]
      exact query
    · intro j js
      subst slot
      exact (h.initIndex 700 (by decide) (by decide)).symm.trans (h.savedOrd.trans mode.2)
    · have keep := (h.initIndex 702 (by decide) (by decide)).symm.trans h.savedMode
      cases slot with
      | none => exact keep.trans mode
      | some j => exact keep.trans mode.1
  have work : V5EllipsoidNativeSearch.Work D (capM n) geo base cap' SG IG := by
    refine { launch.work with scalarFrame := ?_, indexFrame := ?_ }
    · intro j hj
      rcases hj with hj|hj
      · exact launch.work.scalarFrame _ hj
      · change j=Cw at hj
        exact hj.symm ▸ hProof
    · intro j hj
      rcases hj with hj|hj
      · exact launch.work.indexFrame j hj
      · change j=686 ∨ j=688 at hj
        rcases hj with rfl|rfl <;> unfold V5EllipsoidNativeSearch.SlotStable <;> decide
  have checked : RecorderAt t Cw slot [] :=
    ⟨tptr,h.initialized,by rw [← tptr,h.emptyRoot]; cases slot <;> rfl⟩
  have witness : Cw∈SG ∧ 686∈IG ∧ 688∈IG ∧ 690∈IG := by
    exact ⟨.inr rfl,.inr (.inl rfl),.inr (.inr rfl),.inl (by change 690∈stableIndexList; decide)⟩
  let native := fun k hk v past active ready short held record good =>
    StrictRound.run matched i q pos slot (s.index 46) (s.index 11) (s.index 13) (s.index 45) Xw X V leaf Hg B H W point
       k a a b u v past h.placed launch apart valsHigh rhoHigh valBelow rBelow rowInput values leafHeight positive limits.replay hr hv
       limits.rounds hk active ready short held record good
  have geometry := V5EllipsoidNativeSearchModel.geometry r src' geo dim positive
  haveI : row.FixedAccess := by dsimp [row]; infer_instance
  obtain ⟨v,searchRun,stepFrame,held,hist,record,hHeight,res⟩ := StrictLoop.run matched i q slot
    geo base cap' Cw 260 B H (StrictRound.clock n D Xw point) W tape' S I SG IG
    (SolverResidence.Resident F D n m u) row t positive geometry work (fun _ h=>.inl h) (fun _ h=>.inl h)
    witness limits.searchWidth enter.safe_end entry quota boot checked (SolverResidence.follows F D n m u) native
  have spec := V5NativeShortQuery.source_spec G R (V5TightPathsRAM.Universal.covers G)
  obtain ⟨accepted,hit,correct⟩ := V5NativeExactReadout.accepted_correct G r src' _ positive spec res
  let out := V5Exact.readout r accepted
  have outGood : V5Exact.Correct G r out := correct
  have ports : V5ReplayPairRAM.TrialReplay.Layout.OutputAt n D F v :=
    ⟨(held.index _ (by change 76∈stableIndexList; decide)).trans launch.agents,
      (held.index _ (by change 612∈stableIndexList; decide)).trans launch.aliases.left,
      (held.index _ (by change 668∈stableIndexList; decide)).trans launch.aliases.output⟩
  have rawValues (j : Fin D) : v.data (factor F j.val)=r j := by
    have mem : factor F j.val∈ S := .inr (.inl ⟨Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt _⟩)
    exact (held.scalar _ mem).trans (values j)
  have productAt := V5ReplayPairRAM.TrialReplay.Layout.product_resident F v accepted.paths r large ports hit.1 rawValues
  obtain ⟨w,productsRun,productsFrame,dataProducts,_,_⟩ := V5ExactPathProductsRAM.run_accepted
    G outputPorts v tape'.encode r out outGood productAt searchRun.safe_end
    (fun e => (leafHeight e).ratBits) limits.products
  have dataFrame (j : ℕ) (lo : 512≤j) (away : V5ExactPathProductsRAM.Outside (outputBase F D) n j) :
      w.data j=v.data j :=
    productsFrame.dataFrame j (by change j≠312; omega) (by change j≠314; omega)
      (by change V5ExactPathProductsRAM.Outside (v.index 668) n j; rwa [ports.output])
  have indexFrame (j : ℕ) (away : j<280 ∨ 288<j) : w.index j=v.index j :=
    productsFrame.indexFrame j away
  have capProduct : w.index 690=Cw := (indexFrame _ (.inr (by decide))).trans record.addr
  have outProduct : w.index 668=outputBase F D := (indexFrame _ (.inr (by decide))).trans ports.output
  have rootProduct : w.data Cw=v.data Cw := by
    apply dataFrame _ (by omega) (.inr ?_)
    unfold outputBase Cw captured RuntimeWorkspace.scaled RuntimeWorkspace.costs
    omega
  have actualRecorder : RecordedRivals.External w slot (hist.map Prod.fst) := by
    refine ⟨(indexFrame 686 (.inr (by decide))).trans record.agrees.1,?_⟩
    rw [indexFrame 688 (.inr (by decide)),capProduct,rootProduct,←record.addr]
    exact record.agrees.2
  have floorName : r (strictIndex (.floor : V5DecisionSystem.Primitive J))=V5DecisionAlgorithm.factors d .floor :=
    congrArg (V5DecisionAlgorithm.factors d) ((strictNames J).decode_index .floor)
  have vFloor : v.index 610=F := (held.index 610 (by change 610∈stableIndexList; decide)).trans launch.aliases.factor
  have wFloor : w.index 610=F := (indexFrame _ (.inr (by decide))).trans vFloor
  have rf : w.data (w.index 610)=V5DecisionAlgorithm.factors d .floor := by
    rw [wFloor,dataFrame F (by omega) (.inl (by unfold outputBase; omega)),←floorName]
    exact rawValues (strictIndex .floor)
  have wAgent : w.index 550=i.val :=
    (indexFrame _ (.inr (by decide))).trans ((stepFrame.index 550 (by change 550∈stableIndexList; decide)).trans h.agent)
  have square : ratBits ((out.products i)^2)≤W := by
    have sz := StrictFactorHeight.list_height (out.paths i) r leafHeight
    have bound : leaf*(out.paths i).length≤leaf*n := Nat.mul_le_mul_left _ (outGood.pathLength i)
    rw [outGood.product_eq i]
    have hh := (sz.mono bound).pow 2
    exact hh.ratBits.trans (by simpa only [Nat.mul_comm (leaf*n) 2] using limits.square)
  have spillV : v.index 704=u.index 704 := held.index _ (by change 704∈stableIndexList; decide)
  have spillW : w.index 704=u.index 704 := (indexFrame _ (.inr (by decide))).trans spillV
  have finalWords (j : ℕ) (hj : j<9) : w.data (w.index 704+j)=s.data (480+j) := by
    rw [spillW]
    have alo : outputBase F D+n≤u.index 704+j := by
      rw [spillAt]
      unfold outputBase Cw captured RuntimeWorkspace.scaled RuntimeWorkspace.costs
      omega
    have hi : 512≤u.index 704+j := by rw [spillAt]; omega
    exact (dataFrame _ hi (.inr alo)).trans ((held.scalar _ (keepWord j hj)).trans (oldWords j hj))
  have finalIndex (p : ℕ×ℕ) (hp : p∈BracketSpill.slots) : w.index p.2=s.index p.1 := by
    have one : p.2∈stableIndexList ∧ 288<p.2 := by
      simp only [BracketSpill.slots,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (indexFrame _ (.inr one.2)).trans ((stepFrame.index _ one.1).trans (h.headers p hp))
  have outData : w.data (w.index 668+i.val)=out.products i := by
    rw [outProduct,←ports.output]
    exact dataProducts i
  have enough : 3 ≤ W := (Nat.le_add_right 3 _).trans limits.rounds.rowWidth
  obtain ⟨b',t',reportRun,report,restored,readScalars,readIndices⟩ := StrictVerdict.run d f q i matched out outGood
    s w W slot (hist.map Prod.fst) productsRun.safe_end
    ((show ratBits (0:ℚ)≤3 by decide).trans enough)
    ((show ratBits (1:ℚ)≤3 by decide).trans enough)
    wAgent outData rf (by rw [wFloor]; omega) square (by rw [spillW,spillAt]; omega)
    (by rw [capProduct]; omega) finalWords finalIndex actualRecorder
  have imm (j : ℕ) (hj : StrictEntry.immutableIndex j) : j∈stableIndexList ∧ (j<280 ∨ 288<j) := by
    rcases hj with rfl|rfl|⟨lo,hi,even⟩
    · exact ⟨by decide,.inl (by decide)⟩
    · exact ⟨by decide,.inl (by decide)⟩
    · refine ⟨?_,.inr (by omega)⟩
      interval_cases j <;> first | decide | omega
  have frame : V5ParametricBracketRAM.Frame (oracleData bracket (scratch J s cap))
      (oracleIndex bracket (scratch J s cap)) s t' := by
    constructor
    · intro j hj
      change ¬(j=483 ∨ j=486 ∨ (j≤cap ∧ ¬(480≤j ∧ j<489)) ∨ F≤j) at hj
      by_cases lo : j≤cap
      · have d : 480≤j ∧ j<489 := Classical.byContradiction (fun fail => hj (.inr (.inr (.inl ⟨lo,fail⟩))))
        have eq : 480+(j-480)=j := by omega
        have h3 : j-480≠3 := fun bad => hj (.inl (by omega))
        have h6 : j-480≠6 := fun bad => hj (.inr (.inl (by omega)))
        simpa only [eq] using restored.localData (j-480) (by omega) h3 h6
      · have hi : j<F := by omega
        have final : t'.data j=b'.data j := restored.dataFrame j (by omega) (by omega) (.inr (by omega))
        have ar : w.data j=v.data j := dataFrame j (by omega) (.inl (by unfold outputBase; omega))
        exact final.trans ((readScalars j (by simp; omega)).trans
          (ar.trans ((stepFrame.scalar _ (.inl ⟨by omega,hi⟩)).trans (h.stableData _ (by omega) hi))))
    · intro j hj
      change ¬(j=505 ∨ ¬(j=244 ∨ j=246 ∨ (450≤j ∧ j≤484 ∧ j%2=0) ∨ (500≤j ∧ j<508))) at hj
      have pair : StrictEntry.immutableIndex j ∨ (500≤j ∧ j<508) := by
        have either := Classical.not_not.mp (fun bad => hj (.inr bad))
        rcases either with first|second|third|last
        · exact .inl (.inl first)
        · exact .inl (.inr (.inl second))
        · exact .inl (.inr (.inr third))
        · exact .inr last
      rcases pair with hh | ⟨lo,hi⟩
      · obtain ⟨held,sep⟩ := imm j hh
        have noops : j≠696 ∧ j≠698 ∧ ¬BracketSpill.restoreIndex j := by
          rcases hh with rfl|rfl|⟨lo,hi,_⟩ <;> simp [BracketSpill.restoreIndex,BracketSpill.slots] <;> omega
        exact (restored.indexFrame j noops.2.2).trans ((readIndices j noops.1 noops.2.1).trans
          ((indexFrame j sep).trans ((stepFrame.index j held).trans (h.stableIndex j hh))))
      · have p : ∃ p ∈ BracketSpill.slots, p.1=j := by
          interval_cases j
          · exact ⟨(500,700),by decide,rfl⟩
          · exact ⟨(501,718),by decide,rfl⟩
          · exact ⟨(502,720),by decide,rfl⟩
          · exact ⟨(503,722),by decide,rfl⟩
          · exact ⟨(504,702),by decide,rfl⟩
          · exact ⟨(505,724),by decide,rfl⟩
          · exact ⟨(506,726),by decide,rfl⟩
          · exact ⟨(507,728),by decide,rfl⟩
        obtain ⟨p,mem,rfl⟩ := p
        exact restored.localIndex p mem (fun e => hj (.inl e))
  let result := accepts d i out.paths
  have qok := StrictVerdict.agrees d f q i matched out outGood
  exact ⟨t',result,hist,(enter.seq ((searchRun.seq productsRun).seq reportRun)).mono (by simpa only [Nat.add_assoc] using limits.clocks),
    qok,report,hit.2,hHeight,frame⟩

end EF1FPO.StronglyPolynomial.StrictSolve
