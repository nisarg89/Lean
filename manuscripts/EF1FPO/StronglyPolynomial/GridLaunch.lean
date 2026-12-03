import EF1FPO.StronglyPolynomial.PoweredGridService
import EF1FPO.StronglyPolynomial.GridRowEntry
import EF1FPO.StronglyPolynomial.GridOperandWidth
import EF1FPO.StronglyPolynomial.FactorPlacement

/-! Actual powered-grid allocation, factor packet, and native initialization. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridLaunch
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (Mem Safe Inputs)
open V5NativeShortQuery (capM)
open RuntimeWorkspace
open NativePrimitiveNames (gridCount gridFactors)
open GridOperandWidth (leafWidth)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem run (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (C e N M Y L W : ℕ) (s : Mem)
    (entry : PoweredGridService.Entry J b phi N M s) (safe : Safe W s)
    (centerPort : s.index 564=s.index 45)
    (capVal : limitCap (gridCount J) J.n < s.index 11) (capRho : limitCap (gridCount J) J.n < s.index 13)
    (high : factorBase (s.index 46) J.n ≤ Y)
    (box : J.n ≤ Y ∧ J.m ≤ Y ∧ RAM.polyBound C e (N+M) ≤ Y)
    (phiPos : 0 < phi) (centersPos : ∀ i, 0 < b i)
    (numeric : GridOperandWidth.Bounds J b phi L)
    (hv : ∀ i g, V5RamSize.Height L (J.v i g))
    (leaf : leafWidth J.n L ≤ W) (quota : V5NativeSearchSetup.quotaWidth (gridCount J) (capM J.n) ≤ W) :
    let n := J.n
    let D := gridCount J
    let F := factorBase (s.index 46) n
    let X := RAM.polyBound C e (N+M)
    ∃ w a u t,
      (SolverAllocation.fragment true C e).Run (fun q => ratBits q ≤ W) s
        ((V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts C e).eval (N+M)+
          (RuntimeWorkspace.clock true).eval Y) a ∧
      GridFactors.fragment.Run (fun q => ratBits q ≤ W) a (GridFactors.clock n J.m) u ∧
      SolverLaunch.fragment.Run (fun q => ratBits q ≤ W) u
        (V5NativeSearchSetup.timePolynomial.eval (D+capM n+n)+9*V5EllipsoidNativeSearch.limit D (capM n)+18) t ∧
      V5ParametricBudgetRAM.Ready SolverAllocation.budgetPorts C e N M s w ∧
      Placement true n J.m (s.index 46) (s.index 11) (s.index 13) (s.index 45) X w a ∧
      SolverLaunch.Ready F D n J.m X a u t ∧
      GridRowEntry.Input J b phi (s.index 11) F (leafWidth n L) t ∧
      (∀ i : Fin D, t.data (V5NativeSearchSetup.factor F i.val)=gridFactors J b phi i) ∧
      (∀ j, limitCap D n < j → j < F → j≠s.index 46+n → t.data j=s.data j) ∧
      (∀ j, 450 ≤ j → j < 485 → t.index j=s.index j) ∧
      t.index 566=s.index 566 ∧ t.data (s.index 46+n)=phi := by
  let n := J.n
  let D := gridCount J
  let root := s.index 46
  let val := s.index 11
  let rho := s.index 13
  let center := s.index 45
  let F := factorBase root n
  let X := RAM.polyBound C e (N+M)
  let S := stableScalars F D n J.m
  have dim : dimension true J.n J.m = D := GridTrialPacket.dimension J
  have capHigh : 1024 ≤ limitCap D n := by
    unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout
      V5NativeSearchSetup.matrixOrigin
    dsimp
    omega
  change limitCap D n < val at capVal
  change limitCap D n < rho at capRho
  change F ≤ Y at high
  have valEnd : val+n*J.m ≤ center := entry.order.1
  have centrEnd : center+n ≤ root := entry.order.2.1
  have rhoEnd : rho+n ≤ center := entry.order.2.2
  have rf : F=root+n+1 := rfl
  have apart : limitCap D n < F := by omega
  have ci : center ≤ root := (Nat.le_add_right center n).trans centrEnd
  have vi : val ≤ center := (Nat.le_add_right val (n*J.m)).trans valEnd
  have ri : rho ≤ center := (Nat.le_add_right rho n).trans rhoEnd
  have vc : 64 ≤ val := by omega
  have rc : 64 ≤ rho := by omega
  have cc : 64 ≤ center := vc.trans vi
  have fc : 64 ≤ root := cc.trans ci
  have outer : FactorPlacement.Outer J root val rho center :=
    ⟨⟨fc,vc,rc,cc⟩,valEnd.trans ci,rhoEnd.trans ci,centrEnd⟩
  obtain ⟨w,a,init,boot,placed⟩ := SolverAllocation.fragment_correct true C e N M n J.m root val rho center Y W s
    safe entry.inputN entry.inputM entry.rows entry.cols rfl rfl rfl rfl
    ⟨box.1,box.2.1,by omega,by omega,by omega,by omega,box.2.2⟩
  have centerAt : w.index 564=center := (boot.lowFrame 564 (by decide)).trans centerPort
  have cfg := FactorPlacement.grid_setup J b phi root val rho center X w a outer placed
    ((congrFun boot.data 6).trans entry.floorFactor) centerAt
    (fun i g => (congrFun boot.data _).trans (entry.values i g))
    (fun i => (congrFun boot.data _).trans (entry.centers i))
  have levelSafe : V5GridLevelsRAM.Arithmetic (fun q => ratBits q ≤ W) b phi :=
    ⟨numeric.loader.unit.trans leaf,fun e h => (numeric.loader.denominator e h).trans leaf,
      fun i => (numeric.loader.low i).trans leaf,
      fun i e h => (numeric.loader.lowPower i e h).trans leaf,
      fun i k => (numeric.loader.levels i k).trans leaf⟩
  have gainSafe : V5GridGainsRAM.Arithmetic J (fun q => ratBits q ≤ W) :=
    ⟨numeric.gains.zero.trans leaf,numeric.gains.one.trans leaf,fun i j g a b c e h =>
      (numeric.gains.powers i j g a b c e h).trans leaf⟩
  obtain ⟨u,compute,packet⟩ := GridFactors.run J b phi a (fun q => ratBits q ≤ W) init.safe_end cfg phiPos levelSafe gainSafe
  have keepHigh : ∀ j ∈ SolverLaunch.highPorts, u.index j=a.index j := by
    intro j hj
    let p (i : ℕ) := 232 ≤ i ∧ i ∉ ([410,416,8,6,11,42,43,44,418]:List ℕ)
    have cert : SolverLaunch.highPorts.all (fun k => decide (p k))=true := by decide
    obtain ⟨lo,free⟩ := of_decide_eq_true (List.all_eq_true.mp cert j hj)
    exact packet.indexFrame j free (by unfold V5GridLevelsRAM.workIndex; omega)
      (by unfold V5GridGainsRAM.workIndex; omega)
  have keepInput (j : ℕ) (lo : 232 ≤ j) (top : j ≤ 237) : u.index j=a.index j := by
    apply packet.indexFrame
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    · unfold V5GridLevelsRAM.workIndex
      omega
    · unfold V5GridGainsRAM.workIndex
      omega
  have loaded : Inputs (dimension true n J.m) (capM n) n 0 F 0 u := by
    have p := placed.solver
    simpa only [Inputs,keepInput 232 (by decide) (by decide),keepInput 233 (by decide) (by decide),
      keepInput 234 (by decide) (by decide),keepInput 235 (by decide) (by decide),
      keepInput 236 (by decide) (by decide),keepInput 237 (by decide) (by decide)] using p
  have dim' : dimension true n J.m = D := dim
  have safeQuota : V5NativeSearchSetup.quotaWidth (dimension true n J.m) (2*n+2) ≤ W := by
    rw [dim']
    exact quota
  have sep : limitCap (dimension true n J.m) n < F := by rw [dim']; exact apart
  obtain ⟨t,launchRun,start⟩ := SolverLaunch.fragment_correct true n J.m root val rho center X W
    w a u placed keepHigh loaded safeQuota compute.safe_end sep
  rw [dim'] at launchRun start
  have words (j : ℕ) (lo : limitCap D n < j) (hi : j < F) : t.data j=a.data j := by
    have h : j ∈ S := .inl ⟨lo,hi⟩
    exact (start.frames j h).trans (packet.dataFrame j (by omega) (.inl (placed.factors.symm ▸ hi)))
  have back (j : ℕ) (lo : 450 ≤ j) (hi : j < 485) : t.index j=s.index j := by
    have cert : ((addressPlan true).map Prod.fst).all
        (fun i => decide (i.val < 450∨485 ≤ i.val)) = true := by decide
    let i : Fin 720 := ⟨j,by omega⟩
    have notTaken : i ∉ (addressPlan true).map Prod.fst := by
      intro h
      have veto := of_decide_eq_true (List.all_eq_true.mp cert i h)
      change j < 450 ∨ 485 ≤ j at veto
      omega
    have separate : j ∉ ([410,416,8,6,11,42,43,44,418]:List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact (start.protectedIndex j lo hi).trans ((packet.indexFrame j separate
      (by unfold V5GridLevelsRAM.workIndex; omega) (by unfold V5GridGainsRAM.workIndex; omega)).trans
      ((placed.index i notTaken).trans (boot.lowFrame i (by
        intro eq
        have bad : j=684 := congrArg Fin.val eq
        omega))))
  have out : t.index 566=s.index 566 := (start.ports 566 (by decide)).trans
    ((placed.index 566 (by decide)).trans (boot.lowFrame 566 (by decide)))
  have trueVals := GridTrialPacket.factors J b phi F a u placed.factors packet
  have factors (i : Fin D) : t.data (V5NativeSearchSetup.factor F i.val)=gridFactors J b phi i := by
    have cell : V5NativeSearchSetup.factor F i.val ∈ S :=
      .inr (.inl ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩)
    exact (start.frames _ cell).trans (trueVals i)
  have base : leafWidth n L = 3+2*GridOperandWidth.leafHeight n L := rfl
  have size : L ≤ GridOperandWidth.leafHeight n L := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨w,a,u,t,init,compute,launchRun,boot,placed,start,⟨?_,?_,?_,?_⟩,factors,?_,back,out,?_⟩
  · intro i g
    have h : i.val*J.m+g.val<n*J.m := V5GridGainsRAM.flatten_lt i.isLt g.isLt
    have z : val+i.val*J.m+g.val<val+n*J.m := by omega
    have before := z.trans_le (valEnd.trans ci)
    have r : val+i.val*J.m+g.val < F := by omega
    have k : val+i.val*J.m+g.val≠root+n := by omega
    exact (words _ (by omega) r).trans ((placed.data _ k).trans
      ((congrFun boot.data _).trans (entry.values i g)))
  · intro i k
    have h : i.val*V5GridLevelsRAM.span n+k.val < n*V5GridLevelsRAM.span n :=
      V5GridGainsRAM.flatten_lt i.isLt k.isLt
    have limit : 2+n*V5GridLevelsRAM.span n ≤ D := by
      rw [←dim',dimension]
      have kEq : levelCount true n=V5GridLevelsRAM.span n := by
        unfold levelCount V5GridLevelsRAM.span V5Grid.radius V5Grid.exponent
        simp
        ring
      rw [kEq]
      exact Nat.le_add_right _ _
    have mem : F+2+i.val*V5GridLevelsRAM.span n+k.val ∈ S := .inr (.inl ⟨by omega,by omega⟩)
    exact (start.frames _ mem).trans (by simpa only [placed.factors] using packet.levels i k)
  · intro i g
    exact ⟨J.nonneg i g,((hv i g).mono size).ratBits⟩
  · intro i a
    refine ⟨?_,(numeric.levels i a).ratBits⟩
    have h := centersPos i
    unfold V5Grid.level V5Grid.low
    positivity
  · intro j lo hi ne
    exact (words j lo hi).trans ((placed.data j ne).trans (congrFun boot.data j))
  · have rootHigh : limitCap D n < root := capVal.trans_le (vi.trans ci)
    exact (words _ (by omega) (by omega)).trans
      (placed.phi.trans ((congrFun boot.data 6).trans entry.floorFactor))

end EF1FPO.StronglyPolynomial.GridLaunch
