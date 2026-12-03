import EF1FPO.StronglyPolynomial.PoweredGridLayout
import EF1FPO.StronglyPolynomial.GridLaunch
import EF1FPO.StronglyPolynomial.GridFinish
import EF1FPO.StronglyPolynomial.GridResource
import EF1FPO.StronglyPolynomial.ColdReplayProvider

/-! The fixed powered grid call from its represented forest entry. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.PoweredGridService
open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem Safe)
open V5CeilingPassRAM (staysIndex)
open RuntimeWorkspace (dimension limitCap factorBase)
open NativePrimitiveNames (gridCount gridFactors)
open V5NativeShortQuery (capM budget)
open GridOperandWidth (leafHeight leafWidth)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem uniform (arenaC arenaE : ℕ) :
    ∃ (p : BitProgram) (A d C e : ℕ) (_ : (fragment p A d C e).FixedAccess) (P Q : Polynomial ℕ),
      ∀ (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (N M X L W : ℕ) (s : Mem),
        Entry J b phi N M s → N+M ≤ X → J.n+J.m ≤ X →
        (∀ i, 0 < b i) → 1 < phi → (∀ i, J.PositiveRow i) →
        let cap := limitCap (dimension true J.n J.m) J.n
        cap < s.index 11 → cap < s.index 13 →
        max cap (factorBase (s.index 46) J.n) ≤ RAM.polyBound arenaC arenaE X →
        (∀ i g, ratBits (J.v i g) ≤ L) → (∀ i, ratBits (b i) ≤ L) → ratBits phi ≤ L →
        Q.eval (X+L+1) ≤ W → Safe W s →
        ∃ (t : Mem) (w : J.Agent → ℚ), (fragment p A d C e).Run (fun q => ratBits q ≤ W) s (P.eval X) t ∧
          IsGreatest {x | V5Grid.PoweredPostfixed J b phi x} (fun i => (w i : ℝ)) ∧
          V5PoweredBidsRAM.Input J phi w t ∧ V5PoweredBidsRAM.Arithmetic (fun q => ratBits q ≤ W) J phi w ∧
          (∀ i, staysIndex ForestPlacement.held i → t.index i=s.index i) ∧
          (∀ j, cap < j → j < s.index 46 → t.data j=s.data j) := by
  obtain ⟨p,A,d,fx,solver⟩ := GridNativeReadout.exists_controller
  obtain ⟨C₀,e,allowance⟩ := TrialBudget.exists_ambient A d
  let C := 4*C₀+3
  let size := GridResource.scale arenaC arenaE C e
  let P := (GridResource.elapsed p A d C e).comp size
  let Q := GridCapacity.scalar.comp size
  refine ⟨p,A,d,C,e,inferInstance,P,Q,?_⟩
  intro J b phi N M X L W s entry publicDims dims hb hp _
  dsimp only
  intro valHigh ratioHigh arena hv hbBits hpBits width safe
  let n := J.n
  let m := J.m
  let D := gridCount J
  let cap := limitCap D n
  let R₀ := RAM.polyBound C₀ e (N+M)
  let R := RAM.polyBound C e (N+M)
  let Y := size.eval X
  let Yw := size.eval (X+L+1)
  let H := leafHeight n L
  let V := leafWidth n L
  let G := GridTrialPacket.gridSystem J b phi
  let r := gridFactors J b phi
  have dimEq : dimension true J.n J.m = D := GridTrialPacket.dimension J
  have dim : 2 ≤ D := by rw [←dimEq]; unfold dimension; omega
  have capLarge : 1024 ≤ cap := by
    unfold cap limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout
      V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  rw [dimEq] at valHigh ratioHigh arena
  have capVal : cap < s.index 11 := valHigh
  have capRatios : cap < s.index 13 := ratioHigh
  have capRoom : cap ≤ RAM.polyBound arenaC arenaE X := (le_max_left _ _).trans arena
  have aRoom : factorBase (s.index 46) n ≤ RAM.polyBound arenaC arenaE X := (le_max_right _ _).trans arena
  have rootHigh : 64 ≤ s.index 46 := by have o := entry.order; omega
  have rootAfter : cap < s.index 46 := by have o := entry.order; omega
  obtain ⟨Xle, ALe, Rplus⟩ := GridResource.dominates arenaC arenaE C e N M X publicDims
  obtain ⟨Xw, _, _⟩ := GridResource.dominates arenaC arenaE C e N M (X+L+1) (by omega)
  have Ry : R ≤ Y := by change 3*R ≤ Y at Rplus; omega
  have Ylarge : Y ≤ Yw := TrialBudget.monotone _ (by omega)
  have mlarge : m ≤ Y := (Nat.le_add_left J.m J.n).trans (dims.trans Xle)
  have dims₀ : n+m ≤ 2*(N+M+1) := by obtain ⟨nn,mm⟩ := entry.dimensions; change n=N at nn; change m ≤ N+M at mm; omega
  have b₀ : TrialBudget.Bound D n R₀ A d := by
    have h := allowance true (N+M) n m dims₀
    rw [show dimension true n m = D from dimEq] at h
    exact h
  have ample : 4*R₀+3 ≤ R := by
    unfold R R₀ C RAM.polyBound
    rw [Nat.add_mul,Nat.mul_assoc]
    have nonzero : 1 ≤ (N+M+1)^e := Nat.one_le_pow _ _ (by omega)
    omega
  have bR : TrialBudget.Bound D n R A d := GridResource.raise b₀ (by omega)
  have bY : TrialBudget.Bound D n Y A d := GridResource.raise bR Ry
  have sum : n+D ≤ Y := by
    have hn := bR.agents
    have hd := bR.dim
    change 3*R ≤ Y at Rplus
    omega
  have prepWide : GridCapacity.Width D n m R L Yw W := by
    apply GridCapacity.width D n m R L Yw W (bY.dim.trans Ylarge) (bY.normal.trans Ylarge)
      (mlarge.trans Ylarge) (Ry.trans Ylarge) (by change X+L+1 ≤ Yw at Xw; omega)
    simpa only [Q,Polynomial.eval_comp] using width
  have sp : SolverResidence.TrialBudget D n R A d W := by
    have h : TrialBudget.Bound (dimension true n m) n R A d := dimEq.symm ▸ bR
    have y := TrialBudget.actual true n m R A d W h prepWide.controller
    rwa [show dimension true n m = D from dimEq] at y
  have hv' (i : J.Agent) (g : J.Good) : V5RamSize.Height L (J.v i g) := V5RamSize.height_of_ratBits (hv i g)
  have hb' (i : J.Agent) : V5RamSize.Height L (b i) := V5RamSize.height_of_ratBits (hbBits i)
  have hp' : V5RamSize.Height L phi := V5RamSize.height_of_ratBits hpBits
  have numbers := GridOperandWidth.bounds J b phi L hv' hb' hp'
  have positive : ∀ i, 0 < r i := GridTrialPacket.positive J b phi hb (zero_lt_one.trans hp)
  have zero : ratBits (0 : ℚ) ≤ W := entry.zero ▸ safe 7
  obtain ⟨s₁,s₂,q,front⟩ := PoweredGridLayout.enter J b phi N M W s entry safe rootHigh
  have qroot : q.index 46=s.index 46 := front.low 46 (by decide)
  have qval : q.index 11=s.index 11 := front.low 11 (by decide)
  have qrho : q.index 13=s.index 13 := front.low 13 (by decide)
  have rootAfterQ : cap < q.index 46 := by rwa [qroot]
  have apart : cap < factorBase (q.index 46) n := rootAfterQ.trans_le (by unfold factorBase; omega)
  obtain ⟨w,a,u,t,alloc,load,launch,boot,placed,ready,rows,factors,carry,back,output,backupPhi⟩ :=
    GridLaunch.run J b phi C e N M Y L W q front.entry front.savedRun.safe_end front.center
      (by rwa [qval]) (by rwa [qrho]) (by rw [qroot]; exact aRoom.trans ALe)
      ⟨bY.agents,mlarge,Ry⟩ (zero_lt_one.trans hp) hb numbers hv' prepWide.leaves prepWide.launch
  let F := factorBase (q.index 46) n
  let Tpoint := (TrialBudget.pointClock p GridClock.row).eval Y
  have callBudget := GridResource.read_budget p A d R D n Y V W J sum bY.normal bY.agents mlarge rfl Ry
    (capRoom.trans ALe) (TrialBudget.monotone _ Ylarge |>.trans prepWide.search) prepWide.read
  have pairWide (k) (hk : k < V5EllipsoidNativeSearch.horizon D (capM n)) :
      V5ReplayPairRAM.TrialReplay.pairWidth n D k H ≤ W :=
    prepWide.pair k ((bY.round k hk).2.2.1.trans Ylarge)
  have forest : a.index 604=RuntimeWorkspace.forestBase F D n := by
    rw [←dimEq]
    exact placed.forest
  have edges : a.index 606=RuntimeWorkspace.edgeBase F D n := by
    rw [←dimEq]
    exact placed.edge
  have readRaw : ∀ i, ratBits (r i) ≤ V := fun i => (numbers.factors i).ratBits
  have nclock (k) (hk : k < V5EllipsoidNativeSearch.horizon D (capM n)) :
      V5NativeShortPoint.integerClock p (ShortRows.clock n R (GridCell.clock J)) D k
        (V5ShortScaleRAM.gridAt D k) n (budget A d n D k) ≤ Tpoint :=
    TrialBudget.integer_clock p GridClock.row _ D n Y A d k bY J.hn hk
      (GridClock.row_le J R Y bY.agents mlarge Ry)
  have vplace : q.index 11+n*J.m ≤ F := by
    have one : q.index 11+n*J.m ≤ q.index 45 := front.entry.order.1
    have two : q.index 45+n ≤ q.index 46 := front.entry.order.2.1
    exact one.trans ((Nat.le_add_right _ n).trans (two.trans ((Nat.le_add_right _ n).trans (Nat.le_succ _))))
  obtain ⟨hit,beforeCopy,out,compute,_,report⟩ :=
    solver J b phi (q.index 46) (q.index 11) (q.index 13) (q.index 45) R R₀ V W V Y Tpoint
      w a u t (GridClock.trial p A d) placed ready (by rwa [qval]) vplace apart rows positive factors
      readRaw b₀ ample sp prepWide.short prepWide.cut (by have := prepWide.controller; omega)
      nclock (ColdReplayProvider.at_point r G a u t ready forest edges apart dim positive factors
        numbers.factors bR (by have := prepWide.controller; omega) pairWide) callBudget launch.safe_end
  have nAt : t.index 552=J.n := (ready.ports 552 (by decide)).trans placed.agents
  obtain ⟨v,copy,greatest,values,keep,indices⟩ :=
    GridFinish.run J b phi (q.index 46) W t hit beforeCopy out hb hp.le
      (by rwa [qroot]) capLarge compute.safe_end nAt (output.trans front.output) ready.aliases.output report
  have backupWord : s₂.index StrictCallFrame.backupPointer=q.index 46+n := by
    rw [qroot]
    exact front.ports.backup
  have pbat : v.index StrictCallFrame.backupPointer=s₂.index StrictCallFrame.backupPointer :=
    (indices _ (.inr rfl)).trans ((back _ (by decide) (by decide)).trans front.saved.base)
  have valBuf : v.data (s₂.index StrictCallFrame.backupPointer)=s₂.data 6 := by
    have fact : s₂.data 6=phi := (congrFun front.ports.data 6).trans entry.floorFactor
    rw [backupWord,fact]
    exact (keep _ (rootAfterQ.trans_le (Nat.le_add_right _ n)) (.inr rfl)).trans backupPhi
  have copyBuf (p : ℕ×ℕ) (hx : p ∈ StrictCallFrame.slots) : v.index p.2=s₂.index p.1 := by
    have mem : StrictCallFrame.savedIndex p.2 := List.mem_map.mpr ⟨p,hx,rfl⟩
    have cert : (StrictCallFrame.slots.map Prod.snd).all
        (fun j => decide (450 ≤ j ∧ j < 485))=true := by decide
    obtain ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp cert p.2 mem)
    exact (indices _ (.inl mem)).trans ((back _ lo hi).trans (front.saved.copy p hx))
  obtain ⟨rtn,restore,pPhi,pZero,restoreData,restoreIndex,_⟩ :=
    PoweredGridLayout.restore W s₂ v copy.safe_end zero ⟨pbat,valBuf,copyBuf⟩
  have phiRestored : rtn.data 6=phi :=
    pPhi.trans ((congrFun front.ports.data 6).trans entry.floorFactor)
  have before (j : ℕ) (h : staysIndex ForestPlacement.held j) :
      j ∈ StrictCallFrame.slots.map Prod.fst := by
    simp [staysIndex,ForestPlacement.held] at h
    simp [StrictCallFrame.slots]
    tauto
  have smallHeld (j : ℕ) (h : staysIndex ForestPlacement.held j) :
      j < 484 ∧ j ∉ ([30,31,32,33]:List ℕ) := by
    have cert : (StrictCallFrame.slots.map Prod.fst).all
        (fun j => decide (j < 484 ∧ j ∉ ([30,31,32,33]:List ℕ)))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp cert j (before j h))
  have restored (j : ℕ) (h : staysIndex ForestPlacement.held j) : rtn.index j=s.index j := by
    obtain ⟨pr,hr,eq⟩ := List.mem_map.mp (before j h)
    rw [← eq]
    exact (restoreIndex pr hr).trans (front.ports.low _ (eq.symm ▸ (smallHeld j h).1))
  have r8 : rtn.index 8=n := (restored 8 (by simp [staysIndex])).trans entry.rows
  have r6 : rtn.index 6=m := (restored 6 (by simp [staysIndex])).trans entry.cols
  have r28 : rtn.index 28=n*m := (restored 28 (by simp [staysIndex])).trans entry.cells
  obtain ⟨endState,stage,scan⟩ := PoweredGridLayout.scan n m W rtn restore.safe_end r8 r6 r28
  have held (j : ℕ) (h : staysIndex ForestPlacement.held j) : endState.index j=s.index j :=
    (scan.frame j (by have := (smallHeld j h).1; omega) (smallHeld j h).2).trans (restored j h)
  have untouched (j : ℕ) (hi : cap < j) (lo : j < s.index 46) : endState.data j=s.data j := by
    have jl : j < q.index 46 := by rwa [qroot]
    have hF : j < F := by unfold F factorBase; omega
    have ne : j≠q.index 46+n := by omega
    have neq : j≠s.index 46+n := by omega
    exact (congrFun scan.data j).trans ((restoreData j (by omega) (by omega)).trans
      ((keep j hi (.inl jl)).trans ((carry j hi hF ne).trans (front.data j neq))))
  have at32 : endState.index 32=s.index 46 := scan.weight.trans (restored 46 (by simp [staysIndex,ForestPlacement.held]))
  have at30 : endState.index 30=s.index 46+n+1 := by
    rw [scan.bids,restored 46 (by simp [staysIndex,ForestPlacement.held])]
  have input : V5PoweredBidsRAM.Input J phi out.products endState := by
    refine ⟨(held 6 (by simp [staysIndex])).trans entry.cols,(held 8 (by simp [staysIndex])).trans entry.rows,
      (held 28 (by simp [staysIndex])).trans entry.cells,(held 24 (by simp [staysIndex])).trans entry.stop,
      ?_,?_,?_,by rw [scan.columns],by rw [scan.maxima],
      (congrFun scan.data 7).trans pZero,(congrFun scan.data 6).trans phiRestored,?_,?_,?_⟩
    · rw [held 11 (by simp [staysIndex])]; omega
    · rw [held 11 (by simp [staysIndex]),at32]
      have h := entry.order.1
      have h' := entry.order.2.1
      omega
    · rw [at32,at30]; omega
    · intro a
      unfold V5MaskRAM.cell
      rw [held 11 (by simp [staysIndex])]
      have h : a.1.val*J.m+a.2.val < J.n*J.m := V5GridGainsRAM.flatten_lt a.1.isLt a.2.isLt
      have before : s.index 11+a.1.val*J.m+a.2.val < s.index 11+J.n*J.m := by omega
      have start : cap < s.index 11+a.1.val*J.m+a.2.val := capVal.trans_le (by omega)
      have stop : s.index 11+J.n*J.m ≤ s.index 46 :=
        entry.order.1.trans ((Nat.le_add_right _ J.n).trans entry.order.2.1)
      rw [untouched _ start (before.trans_le stop)]
      exact entry.values a.1 a.2
    · intro i
      have positiveWord : (s.index 46+i.val)≠6 ∧ (s.index 46+i.val)≠7 := by omega
      rw [at32,scan.data,restoreData _ positiveWord.1 positiveWord.2,← qroot]
      exact values i
    · intro i
      have q := Real.exp_pos (V5SolverLimit.pathSums out.paths (V5SignSearch.logs r) i)
      rw [report.correct.exp_eq i] at q
      exact (Rat.cast_pos.mp q).le
  have numeric := GridOperandWidth.powered_bids J b phi L W numbers hv' hp' out report.correct prepWide.bids
  have pureResult := NativePrimitiveNames.grid_solution J b phi hb hp.le out report.correct
  have rawRun := alloc.seq (load.seq (launch.seq (compute.seq copy)))
  have run := (Fragment.Run.ofBlock front.backup).seq
    ((Fragment.Run.ofBlock front.portsRun).seq
      (((Fragment.Run.ofBlock front.savedRun).seq (rawRun.seq (Fragment.Run.ofBlock restore))).seq stage))
  refine ⟨endState,out.products,run.mono ?_,pureResult,input,numeric,held,?_⟩
  · have allocation : (V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts C e).eval (N+M) ≤
        (V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts C e).eval Y :=
      TrialBudget.monotone _ (publicDims.trans Xle)
    have loader := GridResource.load_le n m Y bY.agents mlarge
    have init := GridResource.launch_le D n Y bY.dim bY.normal
    have fringe := GridResource.overhead_le n m Y bY.agents mlarge
    simp only [P,Polynomial.eval_comp,GridResource.elapsed,Polynomial.eval_add]
    dsimp only [Y,n,m,D,capM] at allocation loader init fringe ⊢
    omega
  · simpa only [dimEq] using untouched

end EF1FPO.StronglyPolynomial.PoweredGridService
