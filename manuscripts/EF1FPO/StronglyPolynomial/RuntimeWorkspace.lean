import EF1FPO.StronglyPolynomial.SearchEntry
import EF1FPO.StronglyPolynomial.TrialPreparation
import EF1FPO.StronglyPolynomial.GridCell

/-! Fixed address allocation from the active masked input, shared by strict and
powered-grid native solvers. Reuse pinned HeaderPlan and Boot framing. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.RuntimeWorkspace
open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape RAM.Call
open V5NativeSearchSetup (Mem cap base endAddr Inputs Safe layout)

def levelCount (grid : Bool) (n : ℕ) : ℕ := if grid then 4*n*n+4*n+1 else 0
def dimension (grid : Bool) (n m : ℕ) : ℕ := 2+n*levelCount grid n+n*n*m
def factorBase (root n : ℕ) : ℕ := root+n+1
def costs (F D n : ℕ) : ℕ := F+D+n
def scaled (F D n : ℕ) : ℕ := costs F D n+D
def captured (F D n m : ℕ) : ℕ := scaled F D n+n*m
def forestBase (F D n : ℕ) : ℕ := endAddr F D n
def edgeBase (F D n : ℕ) : ℕ := forestBase F D n+3*(n+1)
def send (F D n m : ℕ) : ℕ := edgeBase F D n+6*n*(n+1)*D+(D+n+D+n*m)+128
def rowInput (F D n m N : ℕ) : ℕ := send F D n m+2*N+2*n+2
def rowWeights (F D n m N : ℕ) : ℕ := rowInput F D n m N+n+2
def rowLevels (F D n m N : ℕ) : ℕ := rowWeights F D n m N+2*m
def rowMarks (F D n m N : ℕ) : ℕ := rowLevels F D n m N+2*m
def rowRecords (F D n m N : ℕ) : ℕ := 2*(rowMarks F D n m N+2*m)
def receive (F D n m N : ℕ) : ℕ := rowRecords F D n m N+6*n*m+64

def savedSlots : List ℕ := [66,68,70,72,74,76,78,80,82,84,96,102,104,110,112,236,244,246,
  320,322,324,326,328,330,332,334,336,338,340,342,344,346,
  450,452,454,456,458,460,462,464,466,468,470,472,474,476,478,480,482,484,
  550,552,554,556,558,560,562,566,570,572,574,576,578,588,590,592,594,600,602,604,606,
  610,612,614,616,618,660,662,664,666,668,674,676,678,680,682,684,686,688,690,694,700,702,704,706,718,720,722,724,726,728]

def callback (F D n m N : ℕ) : V5NativeCallback.Layout := by
  refine ⟨64,send F D n m,receive F D n m N,by decide,?_,?_,fun i => i ∈ savedSlots,?_⟩
  · unfold send; omega
  · unfold receive rowRecords rowMarks rowLevels rowWeights rowInput; omega
  · intro i hi
    apply Or.inr
    have that : savedSlots.all (fun j => decide (64 ≤ j ∧ j%2=0))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp that i hi)

structure Raw (n m root val rho weight X : ℕ) (s : Mem) : Prop where
  rows : s.index 8=n
  cols : s.index 6=m
  root : s.index 46=root
  valuations : s.index 11=val
  ratios : s.index 13=rho
  centers : s.index 45=weight
  ordinal : s.index 684=X

abbrev Term := AddressTerm 720
private def r (i : Fin 720) : Term := .reg i

def addressPlan (grid : Bool) : HeaderPlan 720 := [
  (552,r 8),(554,r 6),(556,r 11),(558,r 13),(578,r 45),
  (576, if grid then 4*r 8*r 8+4*r 8+1 else 0),
  (232,2+r 8*r 576+r 8*r 8*r 6),(233,2*r 8+2),(234,r 8),(235,0),
  (236,r 46+r 8+1),(237,0),(562,r 236),(610,r 236),(560,r 46+r 8),
  (708,r 236+r 232+r 234),(682,r 708+r 232),(690,r 682+r 8*r 6),(704,r 690+1),(706,r 690+6),
  (572,r 236+2),(694,r 572+r 8*r 576),(574,r 708+2),(570,r 574+r 8*r 576),
  (604,r 236+2*r 232+6*r 8+2*(r 8*(r 8+1))), (606,r 604+3*(r 8+1)),
  (674,r 606+6*r 8*(r 8+1)*r 232+(r 232+r 234+r 232+r 8*r 6)+128),
  (680,24*r 684+1),(678,r 674+2*r 684+2*r 8+2),
  (588,r 678+r 8+2),(592,r 588+2*r 6),(594,r 592+2*r 6),
  (590,2*(r 594+2*r 6)),(676,r 590+6*r 8*r 6+64)]

def fragment (grid : Bool) : Fragment := .ofBlock (.seq (HeaderPlan.code 724 (addressPlan grid)) (.op (.store 560 6)))
instance (grid : Bool) : (fragment grid).FixedAccess := by unfold fragment; infer_instance

def route : Fragment := .ofBlock (Boot.program [.copy 66 674,.copy 68 676,.copy 96 680,.copy 104 678])

instance : route.FixedAccess := by unfold route; infer_instance

structure Placement (grid : Bool) (n m root val rho weight X : ℕ) (s t : Mem) : Prop where
  solver : Inputs (dimension grid n m) (2*n+2) n 0 (factorBase root n) 0 t
  agents : t.index 552=n
  goods : t.index 554=m
  valuations : t.index 556=val
  ratios : t.index 558=rho
  centers : t.index 578=weight
  arena : t.index 562=factorBase root n
  factors : t.index 610=factorBase root n
  phiReg : t.index 560=root+n
  phi : t.data (root+n)=s.data 6
  count : t.index 576=levelCount grid n
  ordinal : t.index 684=X
  scaledMat : t.index 682=scaled (factorBase root n) (dimension grid n m) n
  capture : t.index 690=captured (factorBase root n) (dimension grid n m) n m
  spill : t.index 704=captured (factorBase root n) (dimension grid n m) n m+1
  query : t.index 706=captured (factorBase root n) (dimension grid n m) n m+6
  levTrue : t.index 572=factorBase root n+2
  gainTrue : t.index 694=factorBase root n+2+n*levelCount grid n
  levShort : t.index 574=costs (factorBase root n) (dimension grid n m) n+2
  gainShort : t.index 570=costs (factorBase root n) (dimension grid n m) n+2+n*levelCount grid n
  forest : t.index 604=forestBase (factorBase root n) (dimension grid n m) n
  edge : t.index 606=edgeBase (factorBase root n) (dimension grid n m) n
  send : t.index 674=send (factorBase root n) (dimension grid n m) n m
  recv : t.index 676=receive (factorBase root n) (dimension grid n m) n m X
  floorExp : t.index 680=24*X+1
  rowInput : t.index 678=rowInput (factorBase root n) (dimension grid n m) n m X
  rowWeights : t.index 588=rowWeights (factorBase root n) (dimension grid n m) n m X
  rowLevels : t.index 592=rowLevels (factorBase root n) (dimension grid n m) n m X
  rowMarks : t.index 594=rowMarks (factorBase root n) (dimension grid n m) n m X
  rowRecords : t.index 590=rowRecords (factorBase root n) (dimension grid n m) n m X
  data : ∀ i ≠ root+n, t.data i=s.data i
  index : ∀ i : Fin 720, i ∉ (addressPlan grid).map Prod.fst → t.index i=s.index i
  high : ∀ i, 800 ≤ i → t.index i=s.index i

private def termReads : Term → Finset (Fin 720)
  | .val _ => ∅
  | .reg i => {i}
  | .binary _ a b => termReads a ∪ termReads b

private def planReads : HeaderPlan 720 → Finset (Fin 720)
  | [] => ∅
  | (dst,t)::tail => termReads t ∪ (planReads tail).erase dst

private theorem term_agrees (t : Term) (x y : Fin 720 → ℕ)
    (same : ∀ i ∈ termReads t, x i=y i) : t.value x=t.value y ∧ t.cost x=t.cost y := by
  induction t with
  | val q => simp [AddressTerm.value, AddressTerm.cost]
  | reg i => exact ⟨same i (by simp [termReads]),rfl⟩
  | binary op a b ha hb =>
    have aa := ha fun i hi => same i (by simpa only [termReads,Finset.mem_union] using Or.inl hi)
    have bb := hb fun i hi => same i (by simpa only [termReads,Finset.mem_union] using Or.inr hi)
    simp only [AddressTerm.value,AddressTerm.cost,aa.1,aa.2,bb.1,bb.2,and_self]

private theorem plan_cost_agrees (p : HeaderPlan 720) (x y : Fin 720 → ℕ)
    (same : ∀ i ∈ planReads p, x i=y i) : p.cost x=p.cost y := by
  induction p generalizing x y with
  | nil => rfl
  | cons curr tail ih =>
    obtain ⟨dst,t⟩ := curr
    have hx := term_agrees t x y (fun i hi => same i (by simpa only [planReads,Finset.mem_union] using Or.inl hi))
    have next (i : Fin 720) (hi : i ∈ planReads tail) :
        Function.update x dst (t.value x) i = Function.update y dst (t.value y) i := by
      by_cases eq : i=dst
      · subst i; simp [hx.1]
      · have orig := same i (by simpa only [planReads,Finset.mem_union,Finset.mem_erase] using Or.inr ⟨eq,hi⟩)
        simpa [eq] using orig
    simp only [HeaderPlan.cost,hx.2,ih _ _ next]

private theorem plan_preserves (p : HeaderPlan 720) (env : Fin 720 → ℕ) (j : Fin 720)
    (h : j ∉ p.map Prod.fst) : p.output env j=env j := by
  induction p generalizing env with
  | nil => rfl
  | cons curr tail ih =>
    obtain ⟨dst,t⟩ := curr
    have apart : j ≠ dst ∧ j ∉ tail.map Prod.fst := by simpa using h
    simp [HeaderPlan.output, ih _ apart.2,apart.1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem input_subset (grid : Bool) : planReads (addressPlan grid) ⊆
    ({6,8,11,13,45,46,684} : Finset (Fin 720)) := by cases grid <;> decide

noncomputable def clock (grid : Bool) : Polynomial ℕ := (addressPlan grid).budget+1

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem fragment_correct (grid : Bool) (n m root val rho weight X Y W : ℕ) (s : Mem)
    (raw : Raw n m root val rho weight X s) (safe : Safe W s)
    (box : n ≤ Y ∧ m ≤ Y ∧ root ≤ Y ∧ val ≤ Y ∧ rho ≤ Y ∧ weight ≤ Y ∧ X ≤ Y) :
    ∃ t, (fragment grid).Run (fun q : ℚ => ratBits q ≤ W) s ((clock grid).eval Y) t ∧
      Placement grid n m root val rho weight X s t := by
  let P := fun q : ℚ => ratBits q ≤ W
  let env : Fin 720 → ℕ := fun i => s.index i.val
  let small : Fin 720 → ℕ := fun i => if i=6 then m else if i=8 then n else if i=11 then val else if i=13 then rho
    else if i=45 then weight else if i=46 then root else if i=684 then X else 0
  have inputs (i : Fin 720) : small i ≤ Y := by
    obtain ⟨hn,hm,hr,hv,hp,hw,hx⟩ := box
    dsimp [small]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  have congruent (i : Fin 720) (h : i ∈ planReads (addressPlan grid)) : env i=small i := by
    have h' := input_subset grid h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h'
    rcases h' with e|e|e|e|e|e|e <;> subst i <;>
      simp [env,small,raw.rows,raw.cols,raw.root,raw.valuations,raw.ratios,raw.centers,raw.ordinal]
  have costBounds := HeaderPlan.cost_le (addressPlan grid) small Y inputs
  have costSame := plan_cost_agrees (addressPlan grid) env small congruent
  obtain ⟨u,k,init,cost,data,idx⟩ := HeaderPlan.correct (P := P) (addressPlan grid) 724 (by decide) s env (fun _ => rfl) safe
  let t := u.putData (u.index 560) (u.data 6)
  have update : t.AllData P := Memory.AllData.putData (P := P) init.safe_end _ (init.safe_end _)
  have setPhi : Block.Eval (Safe W) (.op (.store 560 6)) u 1 t :=
    Block.Eval.op_store _ _ _ init.safe_end update
  have call := Fragment.Run.ofBlock (init.seq setPhi)
  have out (i : Fin 720) : t.index i = (addressPlan grid).output env i := idx i
  have src (i : Fin 720) (h : i ∉ (addressPlan grid).map Prod.fst) : t.index i=s.index i :=
    (out i).trans (plan_preserves _ env _ h)
  have readsHi (i : ℕ) (hi : 800 ≤ i) : t.index i=s.index i := by
    have fp : (HeaderPlan.code 724 (addressPlan grid)).indexWritesBelow 800 = true := by cases grid <;> decide
    exact init.index_frame fp hi
  have at560 : t.index 560 = root+n := by
    have e := out 560
    simpa [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,raw.root,raw.rows] using e
  have u560 : u.index 560 = root+n := at560
  have phi : t.data (root+n)=s.data 6 := by simp [t,u560,congrFun data 6]
  have rest (i : ℕ) (h : i ≠ root+n) : t.data i=s.data i := by
    simp [t,u560,h,congrFun data i]
  have run : (fragment grid).Run (fun q : ℚ => ratBits q ≤ W) s ((clock grid).eval Y) t := by
    apply call.mono
    have hb := cost.trans (costSame.le.trans costBounds)
    simp [clock]
    omega
  have e232 : t.index 232 = dimension grid n m := (out 232).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e233 : t.index 233 = 2*n+2 := (out 233).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e234 : t.index 234 = n := (out 234).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e235 : t.index 235 = 0 := (out 235).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e236 : t.index 236 = factorBase root n := (out 236).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e237 : t.index 237 = 0 := (out 237).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e552 : t.index 552 = n := (out 552).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e554 : t.index 554 = m := (out 554).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e556 : t.index 556 = val := (out 556).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e558 : t.index 558 = rho := (out 558).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e578 : t.index 578 = weight := (out 578).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e562 : t.index 562 = factorBase root n := (out 562).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e610 : t.index 610 = factorBase root n := (out 610).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e576 : t.index 576 = levelCount grid n := (out 576).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e684 : t.index 684 = X := (out 684).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e682 : t.index 682 = scaled (factorBase root n) (dimension grid n m) n := (out 682).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e690 : t.index 690 = captured (factorBase root n) (dimension grid n m) n m := (out 690).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e704 : t.index 704 = captured (factorBase root n) (dimension grid n m) n m+1 := (out 704).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e706 : t.index 706 = captured (factorBase root n) (dimension grid n m) n m+6 := (out 706).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e572 : t.index 572 = (factorBase root n)+2 := (out 572).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e694 : t.index 694 = (factorBase root n)+2+n*levelCount grid n := (out 694).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e574 : t.index 574 = costs (factorBase root n) (dimension grid n m) n+2 := (out 574).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e570 : t.index 570 = costs (factorBase root n) (dimension grid n m) n+2+n*levelCount grid n := (out 570).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e604 : t.index 604 = forestBase (factorBase root n) (dimension grid n m) n := (out 604).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e606 : t.index 606 = edgeBase (factorBase root n) (dimension grid n m) n := (out 606).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e674 : t.index 674 = send (factorBase root n) (dimension grid n m) n m := (out 674).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e676 : t.index 676 = receive (factorBase root n) (dimension grid n m) n m X := (out 676).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e680 : t.index 680 = 24*X+1 := (out 680).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e678 : t.index 678 = rowInput (factorBase root n) (dimension grid n m) n m X := (out 678).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e588 : t.index 588 = rowWeights (factorBase root n) (dimension grid n m) n m X := (out 588).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e592 : t.index 592 = rowLevels (factorBase root n) (dimension grid n m) n m X := (out 592).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e594 : t.index 594 = rowMarks (factorBase root n) (dimension grid n m) n m X := (out 594).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  have e590 : t.index 590 = rowRecords (factorBase root n) (dimension grid n m) n m X := (out 590).trans (by
    cases grid <;> simp [addressPlan,HeaderPlan.output,r,AddressTerm.value,AddressOp.value,env,
      raw.rows,raw.cols,raw.valuations,raw.ratios,raw.centers,raw.root,raw.ordinal,
      dimension,levelCount,factorBase,costs,scaled,captured,forestBase,edgeBase,endAddr,send,receive,
      rowInput,rowWeights,rowLevels,rowMarks,rowRecords,Nat.add_assoc,Nat.mul_assoc])
  refine ⟨t,run,?_⟩
  exact {
    solver := ⟨e232,e233,e234,e235,e236,e237⟩
    agents := e552
    goods := e554
    valuations := e556
    ratios := e558
    centers := e578
    arena := e562
    factors := e610
    count := e576
    ordinal := e684
    scaledMat := e682
    capture := e690
    spill := e704
    query := e706
    levTrue := e572
    gainTrue := e694
    levShort := e574
    gainShort := e570
    forest := e604
    edge := e606
    send := e674
    recv := e676
    floorExp := e680
    rowInput := e678
    rowWeights := e588
    rowLevels := e592
    rowMarks := e594
    rowRecords := e590
    phiReg := at560
    phi := phi
    data := rest
    index := src
    high := readsHi }


theorem route_correct (m : Mem) (W : ℕ) (safe : Safe W m) :
    ∃ t, route.Run (fun q : ℚ => ratBits q ≤ W) m 4 t ∧ t.index 66=m.index 674 ∧ t.index 68=m.index 676 ∧
      t.index 96=m.index 680 ∧ t.index 104=m.index 678 ∧ t.data=m.data ∧
      (∀ j, j ≠ 66 → j ≠ 68 → j ≠ 96 → j ≠ 104 → t.index j=m.index j) := by
  let ops := [Boot.AddressOp.copy 66 674,.copy 68 676,.copy 96 680,.copy 104 678]
  let t := Boot.applyOps ops m
  have run : route.Run (fun q : ℚ => ratBits q ≤ W) m 4 t :=
    Fragment.Run.ofBlock (Boot.ops_spec (fun q : ℚ => ratBits q ≤ W) ops m safe)
  refine ⟨t,run,by simp [t,ops,Boot.applyOps,Boot.AddressOp.apply],
    by simp [t,ops,Boot.applyOps,Boot.AddressOp.apply],by simp [t,ops,Boot.applyOps,Boot.AddressOp.apply],
    by simp [t,ops,Boot.applyOps,Boot.AddressOp.apply],Boot.ops_data ops m,?_⟩
  intro j h66 h68 h96 h104
  simp [t,ops,Boot.applyOps,Boot.AddressOp.apply,h66,h68,h96,h104]

def limitCap (D n : ℕ) : ℕ := cap D (2*n+2) n (V5EllipsoidNativeSearch.limit D (2*n+2))

def stableScalars (F D n m : ℕ) : Set ℕ := {j |
  (limitCap D n < j ∧ j < F) ∨ (F ≤ j ∧ j < F+D) ∨
    (scaled F D n ≤ j ∧ j < captured F D n m) ∨
    (captured F D n m+1 ≤ j ∧ j < captured F D n m+10)}

def stableIndexList : List ℕ := [66,68,69,71,76,82,96,104,236,244,246,
  450,452,454,456,458,460,462,464,466,468,470,472,474,476,478,480,482,484,
  550,552,554,556,558,560,562,566,570,572,574,576,578,588,590,592,594,600,602,604,606,
  610,612,614,616,618,660,662,664,666,668,674,676,678,680,682,684,690,694,700,702,704,706,718,720,722,724,726,728]

def stableIndices : Set ℕ := {j | j ∈ stableIndexList}

private theorem workspace_high (D n : ℕ) : 1024 ≤ limitCap D n ∧ (layout D).c+D ≤ limitCap D n := by
  unfold limitCap cap base layout V5NativeSearchSetup.matrixOrigin
  dsimp
  omega

theorem stability {F D n m : ℕ} (apart : limitCap D n < F) :
    (∀ i ∈ stableScalars F D n m, limitCap D n < i) ∧
    (∀ i ∈ stableIndices, V5EllipsoidNativeSearch.SlotStable i) := by
  constructor
  · intro i h
    unfold stableScalars at h
    simp only [Set.mem_setOf_eq] at h
    simp only [captured,scaled,costs] at h
    omega
  · intro i h
    have every : stableIndexList.all (fun j => decide (40 ≤ j ∧ j ≠ 41 ∧ j ≠ 86 ∧ j ≠ 87 ∧ j ≠ 88))=true := by decide
    have z : 40 ≤ i ∧ i ≠ 41 ∧ i ≠ 86 ∧ i ≠ 87 ∧ i ≠ 88 := of_decide_eq_true (List.all_eq_true.mp every i h)
    exact ⟨.inr (.inr z.1),z.2⟩

private theorem workspace_room (F D n m X : ℕ) :
    F < send F D n m ∧ captured F D n m+10 ≤ send F D n m ∧
    send F D n m+2*X+2*n+1 ≤ receive F D n m X := by
  unfold send edgeBase forestBase endAddr
  unfold captured scaled costs
  unfold receive rowRecords rowMarks rowLevels rowWeights rowInput
  unfold send edgeBase forestBase endAddr at *
  omega

theorem raw {F D n m X B : ℕ} (s : Mem) (apart : limitCap D n < F) (budget : B ≤ X)
    (center : s.index 6=(layout D).c) (sendAt : s.index 66=send F D n m)
    (recvAt : s.index 68=receive F D n m X) (nAt : s.index 76=n)
    (costAt : s.index 82=costs F D n) :
    EF1FPO.StronglyPolynomial.TrialPreparation.Raw (callback F D n m X) n D B s (stableScalars F D n m) := by
  obtain ⟨high,centerEnd⟩ := workspace_high D n
  obtain ⟨boundF,boundCap,boundRecv⟩ := workspace_room F D n m X
  have hiCost : s.index 6+D ≤ s.index 82 := by rw [center,costAt]; unfold costs; omega
  have loCost : s.index 82+D ≤ send F D n m := by rw [costAt]; unfold captured scaled at boundCap; omega
  have receiveRoom : send F D n m+2*B+2*n+1 ≤ receive F D n m X := by omega
  refine ⟨by change 16 ≤ 64; decide,le_rfl,by change 64 < send F D n m; omega,sendAt,recvAt,nAt,hiCost,loCost,receiveRoom,?_,?_⟩
  · intro i hi
    change i ∈ savedSlots
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with w|w|w|w|w|w|w|w|w|w|w|w|w <;> subst i <;> decide
  · intro i hi
    have above := (stability apart).1 i hi
    have dataLo : 64 ≤ i := by omega
    have dataIrrel : i ≠ 64 := by omega
    have lowCap : i < send F D n m := by
      change (limitCap D n < i ∧ i < F) ∨ (F ≤ i ∧ i < F+D) ∨
        (scaled F D n ≤ i ∧ i < captured F D n m) ∨
        (captured F D n m+1 ≤ i ∧ i < captured F D n m+10) at hi
      unfold captured scaled costs at boundCap hi
      omega
    refine ⟨dataLo,lowCap,dataIrrel,?_⟩
    change i < s.index 82 ∨ s.index 82+D ≤ i
    rw [costAt]
    change (limitCap D n < i ∧ i < F) ∨ (F ≤ i ∧ i < F+D) ∨
      (scaled F D n ≤ i ∧ i < captured F D n m) ∨
      (captured F D n m+1 ≤ i ∧ i < captured F D n m+10) at hi
    simp only [captured,scaled,costs] at hi ⊢
    omega

end EF1FPO.StronglyPolynomial.RuntimeWorkspace
