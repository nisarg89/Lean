import EF1FPO.StronglyPolynomial.PoweredGridService

/-! The public grid call uses the same forest backup and the already verified
explicit copy instructions. The final header reuses the expired solver scratch. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.PoweredGridLayout
open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Call RAM.Tape
open V5NativeSearchSetup (Mem Safe)
open StrictCallFrame (backupPointer)

structure Ports (n : ℕ) (s a : Mem) : Prop where
  backup : a.index backupPointer=s.index 46+n
  center : a.index 564=s.index 45
  output : a.index 566=s.index 46
  low : ∀ j < 484, a.index j=s.index j
  data : a.data=s.data

theorem ports (n W : ℕ) (s : Mem) (safe : Safe W s) (rows : s.index 8=n) :
    ∃ u a, Block.Eval (Safe W) EndpointPass.backupHeader s (4*n+3) u ∧
      Block.Eval (Safe W) (Boot.program PoweredGridService.setPorts) u 2 a ∧ Ports n s a := by
  obtain ⟨u,backupRun,receipt⟩ := EndpointPass.backup_run n W s safe rows
  let a := Boot.applyOps PoweredGridService.setPorts u
  have portsRun := Boot.ops_spec (fun q : ℚ => ratBits q ≤ W) PoweredGridService.setPorts u backupRun.safe_end
  refine ⟨u,a,backupRun,portsRun,?_,?_,?_,?_,(Boot.ops_data _ _).trans receipt.data⟩
  · simpa [a,PoweredGridService.setPorts,Boot.applyOps,Boot.AddressOp.apply,StrictCallFrame.backupPointer]
      using receipt.place
  · simpa [a,PoweredGridService.setPorts,Boot.applyOps,Boot.AddressOp.apply]
      using receipt.frame 45 (by decide) (by decide)
  · simpa [a,PoweredGridService.setPorts,Boot.applyOps,Boot.AddressOp.apply]
      using receipt.frame 46 (by decide) (by decide)
  · intro j hj
    simpa [a,PoweredGridService.setPorts,Boot.applyOps,Boot.AddressOp.apply,
      show j≠564 by omega,show j≠566 by omega] using
      receipt.frame j (by unfold backupPointer; omega) (by omega)

structure ReturnFrame (s u : Mem) : Prop where
  pointer : u.index backupPointer=s.index backupPointer
  phi : u.data (s.index backupPointer)=s.data 6
  copies : ∀ p ∈ StrictCallFrame.slots, u.index p.2=s.index p.1

theorem restore (W : ℕ) (s u : Mem) (safe : Safe W u) (zero : ratBits (0 : ℚ)≤W)
    (receipt : ReturnFrame s u) :
    ∃ t, Block.Eval (Safe W) StrictCallFrame.restoreBlock u 19 t ∧
      t.data 6=s.data 6 ∧ t.data 7=0 ∧
      (∀ j, j≠6 → j≠7 → t.data j=u.data j) ∧
      (∀ p ∈ StrictCallFrame.slots, t.index p.1=s.index p.1) ∧
      (∀ j, ¬StrictCallFrame.outerIndex j → t.index j=u.index j) := by
  let a := Boot.applyOps StrictCallFrame.restoreOps u
  let b := a.putData 6 (a.data (a.index backupPointer))
  let t := b.putData 7 0
  have e := Boot.ops_spec (fun q : ℚ => ratBits q ≤ W) StrictCallFrame.restoreOps u safe
  have sa : a.AllData (fun q => ratBits q ≤ W) := e.safe_end
  have sb : b.AllData (fun q => ratBits q ≤ W) := sa.putData _ (sa (a.index backupPointer))
  have st : t.AllData (fun q => ratBits q ≤ W) := sb.putData _ zero
  have dataAt : a.data=u.data := Boot.ops_data _ _
  have addr (j : ℕ) (free : ¬StrictCallFrame.outerIndex j) : a.index j=u.index j := by
    simp [StrictCallFrame.outerIndex,StrictCallFrame.slots,not_or] at free
    simp [a,StrictCallFrame.restoreOps,StrictCallFrame.slots,Boot.applyOps,Boot.AddressOp.apply,free]
  have ptr : a.index backupPointer=s.index backupPointer :=
    (addr _ (by unfold StrictCallFrame.outerIndex; decide)).trans receipt.pointer
  have run : Block.Eval (Safe W) StrictCallFrame.restoreBlock u 19 t := by
    exact e.seq ((Block.Eval.op_load a _ _ sa sb).seq
      ((Block.Eval.op_const b _ _ sb st).seq (.skip st)))
  refine ⟨t,run,by simp [t,b,ptr,dataAt,receipt.phi],by simp [t],?_,?_,fun j h => addr j h⟩
  · intro j h6 h7
    simp [t,b,dataAt,h6,h7]
  · intro p hp
    have atP : a.index p.1=u.index p.2 := by
      simp only [StrictCallFrame.slots,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [a,StrictCallFrame.restoreOps,StrictCallFrame.slots,Boot.applyOps,Boot.AddressOp.apply]
    exact atP.trans (receipt.copies p hp)

structure Scan (n m : ℕ) (s t : Mem) : Prop where
  weight : t.index 32=s.index 46
  bids : t.index 30=s.index 46+n+1
  columns : t.index 33=t.index 30+n*m
  maxima : t.index 31=t.index 33+m
  data : t.data=s.data
  frame : ∀ j < 768, j ∉ ([30,31,32,33] : List ℕ) → t.index j=s.index j

theorem scan (n m W : ℕ) (s : Mem) (safe : Safe W s) (rows : s.index 8=n)
    (cols : s.index 6=m) (cells : s.index 28=n*m) :
    ∃ t, (Fragment.ofBlock (HeaderPlan.code 768 PoweredGridService.scanPlan)).Run
      (fun q => ratBits q≤W) s (4*(n+n*m+m)+40) t ∧
      Scan n m s t := by
  let env : Fin 768 → ℕ := fun i => s.index i.val
  obtain ⟨t,k,run,hk,data,out⟩ := HeaderPlan.correct (P := fun q : ℚ => ratBits q ≤ W)
    PoweredGridService.scanPlan 768 le_rfl s env (fun _ => rfl) safe
  have t32 : t.index 32=s.index 46 := by
    simpa [env,PoweredGridService.scanPlan,HeaderPlan.output,AddressTerm.value,AddressOp.value]
      using out (32 : Fin 768)
  have t30 : t.index 30=s.index 46+n+1 := by
    simpa [env,PoweredGridService.scanPlan,HeaderPlan.output,AddressTerm.value,AddressOp.value,rows]
      using out (30 : Fin 768)
  have t33 : t.index 33=t.index 30+n*m := by
    simpa [env,PoweredGridService.scanPlan,HeaderPlan.output,AddressTerm.value,AddressOp.value,cells,rows,t30]
      using out (33 : Fin 768)
  have t31 : t.index 31=t.index 33+m := by
    have raw : t.index 31=s.index 46+n+1+n*m+m := by
      simpa [env,PoweredGridService.scanPlan,HeaderPlan.output,AddressTerm.value,AddressOp.value,rows,cols,cells]
        using out (31 : Fin 768)
    simpa only [t33,t30] using raw
  have tick : PoweredGridService.scanPlan.cost env ≤ 4*(n+n*m+m)+40 := by
    simp [env,PoweredGridService.scanPlan,HeaderPlan.cost,AddressTerm.cost,AddressTerm.value,
      AddressOp.cost,AddressOp.value,rows,cols,cells] <;> omega
  have frame (j : ℕ) (lo : j<768) (hj : j ∉ ([30,31,32,33] : List ℕ)) : t.index j=s.index j := by
    have ne (x : Fin 768) (mem : x.val ∈ ([30,31,32,33] : List ℕ)) : (⟨j,lo⟩ : Fin 768) ≠ x :=
      fun eq => hj (by simpa [←congrArg Fin.val eq] using mem)
    have h30 := ne 30 (by decide)
    have h31 := ne 31 (by decide)
    have h32 := ne 32 (by decide)
    have h33 := ne 33 (by decide)
    simpa only [PoweredGridService.scanPlan,HeaderPlan.output,Function.update_of_ne h30,
      Function.update_of_ne h31,Function.update_of_ne h32,Function.update_of_ne h33,env]
      using out ⟨j,lo⟩
  exact ⟨t,(Fragment.Run.ofBlock run).mono (hk.trans tick),⟨t32,t30,t33,t31,data,frame⟩⟩
structure Front {J : Instance} (b : J.Agent → ℚ) (phi : ℚ) (N M W : ℕ)
    (s h a q : Mem) : Prop where
  backup : Block.Eval (Safe W) EndpointPass.backupHeader s (4*J.n+3) h
  portsRun : Block.Eval (Safe W) (Boot.program PoweredGridService.setPorts) h 2 a
  savedRun : Block.Eval (Safe W) StrictCallFrame.saveBlock a 18 q
  ports : Ports J.n s a
  saved : StrictCallFrame.Saved a q
  entry : PoweredGridService.Entry J b phi N M q
  center : q.index 564=q.index 45
  output : q.index 566=q.index 46
  low : ∀ j < 450, q.index j=s.index j
  data : ∀ j, j≠s.index 46+J.n → q.data j=s.data j

theorem enter (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (N M W : ℕ) (s : Mem)
    (entry : PoweredGridService.Entry J b phi N M s) (safe : Safe W s)
    (high : 64 ≤ s.index 46) :
    ∃ h a q, Front b phi N M W s h a q := by
  obtain ⟨h,a,bk,ops,ready⟩ := ports J.n W s safe entry.rows
  obtain ⟨q,sv,saved⟩ := StrictCallFrame.save_run W a ops.safe_end
  have low (j : ℕ) (hj : j<450) : q.index j=s.index j := by
    have cert : (StrictCallFrame.slots.map Prod.snd).all (fun j => decide (450≤j))=true := by decide
    have miss : ¬StrictCallFrame.savedIndex j := by
      intro bad
      have hb := of_decide_eq_true (List.all_eq_true.mp cert j bad)
      omega
    exact (saved.frame.index_eq j miss).trans (ready.low j (by omega))
  have centers : q.index 564=q.index 45 :=
    (saved.frame.index_eq 564 (by unfold StrictCallFrame.savedIndex; decide)).trans
      (ready.center.trans (low 45 (by decide)).symm)
  have output : q.index 566=q.index 46 :=
    (saved.frame.index_eq 566 (by unfold StrictCallFrame.savedIndex; decide)).trans
      (ready.output.trans (low 46 (by decide)).symm)
  have stable (j : ℕ) (hj : j≠s.index 46+J.n) : q.data j=s.data j :=
    (saved.frame.data_eq j (by simpa only [ready.backup] using hj)).trans (congrFun ready.data j)
  have hi (j : ℕ) (hj : j < s.index 46) : q.data j=s.data j :=
    stable j (by omega)
  have vals : ∀ (i : J.Agent) (g : J.Good), q.data (q.index 11+i.val*J.m+g.val)=J.v i g := by
    intro i g
    rw [low 11 (by decide)]
    have cell : i.val*J.m+g.val<J.n*J.m := V5GridGainsRAM.flatten_lt i.isLt g.isLt
    have ord := entry.order
    rw [hi _ (by omega)]
    exact entry.values i g
  have bs : ∀ i : J.Agent, q.data (q.index 45+i.val)=b i := by
    intro i
    rw [low 45 (by decide)]
    have ord := entry.order.2.1
    have h := i.isLt
    rw [hi _ (by omega)]
    exact entry.centers i
  have phiAt : q.data 6=phi := (stable 6 (by omega)).trans entry.floorFactor
  have zeroAt : q.data 7=0 := (stable 7 (by omega)).trans entry.zero
  refine ⟨h,a,q,bk,ops,sv,ready,saved,⟨(low 41 (by decide)).trans entry.inputN,
    (low 42 (by decide)).trans entry.inputM,entry.dimensions,(low 8 (by decide)).trans entry.rows,
    (low 6 (by decide)).trans entry.cols,(low 28 (by decide)).trans entry.cells,
    (low 24 (by decide)).trans entry.stop,zeroAt,phiAt,bs,vals,?_⟩,centers,output,low,stable⟩
  rw [low 11 (by decide),low 13 (by decide),low 45 (by decide),low 46 (by decide)]
  exact entry.order

end EF1FPO.StronglyPolynomial.PoweredGridLayout
