import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedSquareWord
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedMarketChoice

/-! The complete charged bit controller, from signed comparison rows to item owners. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedBitAllocation
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming BivaluedBitQuery

def flow (x : Input) : List ℕ :=
  BivaluedMarketFlow.run (BivaluedMarketPacket.packet (BivaluedSquareWord.data x))

def owner (x : Input) (g : ℕ) : ℕ :=
  BivaluedMarketChoice.column (BivaluedAssignmentTable.order x.1 x.2.1,g,flow x)/(2*upperSize x.1 x.2.1+1)

def bits (x : Input) : List Bool :=
  (List.range (x.2.1*x.1)).map fun t => decide (t%x.1 < owner x (t/x.1))

private abbrev FlowWord := listCode Nat.bits
private abbrev Columns := prodCode unaryCode FlowWord
private abbrev Slots := prodCode unaryCode Columns
private abbrev Prepared := prodCode unaryCode Slots

private def indicator (p : ℕ × (ℕ × (ℕ × (ℕ × List ℕ)))) : Bool :=
  let (t,n,width,k,f) := p
  decide (t%n < BivaluedMarketChoice.column (k,t/n,f)/width)

private noncomputable def indicatorP : Procedure (prodCode unaryCode Prepared) boolCode indicator := by
  let t := first unaryCode Prepared
  let p := second unaryCode Prepared
  let n := (first unaryCode Slots).comp p
  let slots := (second unaryCode Slots).comp p
  let width := (first unaryCode Columns).comp slots
  let cols := (second unaryCode Columns).comp slots
  let k := (first unaryCode FlowWord).comp cols
  let f := (second unaryCode FlowWord).comp cols
  let g := BivaluedUnaryDivision.quotient.comp (t.pair n)
  let i := BivaluedUnaryDivision.remainder.comp (t.pair n)
  let chosen := BivaluedMarketChoice.program.comp (k.pair (g.pair f))
  let result := BivaluedUnaryDivision.quotient.comp (chosen.pair width)
  exact binaryLt.comp ((unaryToBits.comp i).pair (unaryToBits.comp result))

noncomputable def program : Procedure inputCode (listCode boolCode) bits := by
  let n := first unaryCode (prodCode unaryCode id)
  let m := (first unaryCode id).comp (second unaryCode (prodCode unaryCode id))
  let nm := unaryMul.comp (m.pair n)
  let h := BivaluedUnaryDivision.upper.comp (n.pair m)
  let width := unarySuccessor.comp (unaryMul.comp ((constant inputCode unaryCode 2).pair h))
  let k := unaryMul.comp (n.pair width)
  let f := BivaluedMarketFlow.program.comp (BivaluedMarketPacket.program.comp BivaluedSquareWord.program)
  let context := n.pair (width.pair (k.pair f))
  exact (tabulate false (f:=fun p i => indicator (i,p)) indicatorP).comp (nm.pair context)

theorem owner_correct {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ) (g : Fin m) :
    owner (BivaluedBitGraphCorrect.packet v) g.val=(BivaluedSolver.solve hn v g).val := by
  let H := BivaluedSolution.highItems v
  let t := BivaluedCostCompression.compress (BivaluedSolver.intercept v) (n+m+2)
  let a := BivaluedAssignmentTable.allowedTable hn H
  let w := BivaluedAssignmentTable.weightTable hn H t (n+1)
  let R := BivaluedAssignmentTable.radius n m (BivaluedCostCompression.bound n (n+m+2)) (n+1)
  let i := BivaluedAssignmentTable.leftCode hn m (.inl g)
  let j := BivaluedMatchingSolver.choice a w R i
  have source : flow (BivaluedBitGraphCorrect.packet v) =
      BivaluedMarketFlow.run (PriceGame.Market.InitializeMachine.typed (BivaluedMatchingSolver.market a w R) 1 (fun _ => 1)) := by
    unfold flow
    rw [BivaluedSquareWord.data_correct hn (Nat.zero_lt_of_lt g.isLt) v]
    exact congrArg BivaluedMarketFlow.run (BivaluedMarketPacket.typed_correct a w R)
  change BivaluedMarketChoice.column (BivaluedAssignmentTable.order n m,i.val,_) / (2*upperSize n m+1) = _
  rw [source,BivaluedMarketChoice.column_correct a w R i]
  exact BivaluedSlotIndex.owner j

private theorem coded_length (xs : List Bool) : (listCode boolCode xs).length = 4*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [listCode_length_cons,ih]; change 2*1+2+(4*xs.length+1)=4*(xs.length+1)+1; omega

private theorem coded_cell (xs : List Bool) (t : ℕ) (ht : t < xs.length) :
    (listCode boolCode xs).getD (4*t+2) false = xs.getD t false := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => rfl
    | succ t =>
      change (true::true::b::false::listCode boolCode bs).getD (4*(t+1)+2) false = bs.getD t false
      have eq : 4*(t+1)+2 = (4*t+2)+1+1+1+1 := by omega
      rw [eq]
      exact ih t (by simpa using ht)

theorem bits_length (x : Input) : (listCode boolCode (bits x)).length = 4*(x.2.1*x.1)+1 := by simp [coded_length,bits]

theorem cell_correct {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ) (g : Fin m) (i : Fin n) :
    (listCode boolCode (bits (BivaluedBitGraphCorrect.packet v))).getD (4*(g.val*n+i.val)+2) false =
      decide (i.val < (BivaluedSolver.solve hn v g).val) := by
  let x := BivaluedBitGraphCorrect.packet v
  have lt : g.val*n+i.val < m*n := by
    have h := Nat.mul_le_mul_right n g.isLt
    rw [Nat.succ_mul] at h
    omega
  rw [coded_cell _ _ (by simpa [bits,BivaluedBitGraphCorrect.packet] using lt)]
  rw [List.getD_eq_getElem _ _ (by simpa [bits,BivaluedBitGraphCorrect.packet] using lt)]
  simp only [bits,List.getElem_map,List.getElem_range]
  change decide ((g.val*n+i.val)%n < owner x ((g.val*n+i.val)/n)) = _
  rw [show g.val*n+i.val=i.val+n*g.val by ring,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt i.isLt,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,owner_correct hn v g]

theorem deployed (o : OracleSpec.WordOracle) (x : Input) :
    (OracleSpec.BitCode.deploy program).ComputesWithin o (inputCode x)
      (3*program.bound.eval (inputCode x).length+2*(inputCode x).length+2)
      (fun h out => h=[] ∧ out=listCode boolCode (bits x)) :=
  OracleSpec.BitCode.deploy_correct program o x

end FairDivision.FE.MixedManna.Interval.BivaluedBitAllocation
