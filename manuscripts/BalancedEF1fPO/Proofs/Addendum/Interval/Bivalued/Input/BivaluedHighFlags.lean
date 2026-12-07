import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBitGraphCorrect

/-! High-item flags for the exact compressed assignment table. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedHighFlags
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming
open BivaluedBitQuery

abbrev At := ℕ × (ℕ × Input)
def atCode : At → List Bool := prodCode unaryCode (prodCode unaryCode inputCode)

def high (p : At) : Bool :=
  let (g,i,x) := p
  let a := i*x.2.1+BivaluedBitExtrema.select false (x,i)
  let b := i*x.2.1+g
  flag (x,a,a,b,b,x.1+x.2.1+2)

noncomputable def program : Procedure atCode boolCode high := by
  let rowCode := prodCode unaryCode inputCode
  let g := first unaryCode rowCode
  let row := second unaryCode rowCode
  let i := (first unaryCode inputCode).comp row
  let x := (second unaryCode inputCode).comp row
  let n := (first unaryCode (prodCode unaryCode id)).comp x
  let m := (first unaryCode id).comp ((second unaryCode (prodCode unaryCode id)).comp x)
  let lo := (BivaluedBitExtrema.selectProgram false).comp (x.pair i)
  let offset := unaryMul.comp (i.pair m)
  let a := unaryAdd.comp (offset.pair lo)
  let b := unaryAdd.comp (offset.pair g)
  let r := unaryAdd.comp ((unaryAdd.comp (n.pair m)).pair (constant atCode unaryCode 2))
  exact (flagProgram.comp (x.pair (a.pair (a.pair (b.pair (b.pair r)))))).congrFun (fun _ => rfl)

theorem correct {n m : ℕ} (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    high (g.val,i.val,BivaluedBitGraphCorrect.packet v) = decide (g ∈ BivaluedSolution.highItems v i) := by
  have hm : 0 < m := Nat.zero_lt_of_lt g.isLt
  let x := BivaluedBitGraphCorrect.packet v
  let r := n+m+2
  let lo := BivaluedDenseTable.select r x.2.2 hm i false
  let a := finProdFinEquiv (i,lo)
  let b := finProdFinEquiv (i,g)
  have semantic := BivaluedBitGraphCorrect.read_correct v (a,a,b,b,BivaluedDenseTable.zero r)
  have inputLow : v i lo=BivaluedSolution.rowLow v i := (BivaluedDenseTable.selected_values (r:=r) v hm i).1
  have cell : BivaluedDenseTable.rawLT r x.2.2 a b = decide (BivaluedDenseTable.flat v a < BivaluedDenseTable.flat v b) :=
    BivaluedDenseTable.raw_order (r:=r) (BivaluedDenseTable.flat v) a b
  change flag (x,_,_,_,_,_) = _
  simp only [BivaluedBitGraphCorrect.select_correct v hm]
  have address (j : Fin m) : i.val*m+j.val=(finProdFinEquiv (i,j)).val := by
    change _=j.val+m*i.val
    ring
  change flag (x,i.val*m+lo.val,i.val*m+lo.val,i.val*m+g.val,i.val*m+g.val,r) = _
  rw [address lo,address g]
  rw [show flag (x,a.val,a.val,b.val,b.val,r)=BivaluedDenseTable.rawLT r x.2.2 a b from semantic,cell]
  simpa only [BivaluedSolution.highItems,Finset.mem_filter,Finset.mem_univ,true_and,BivaluedDenseTable.flat,
    a,b,Equiv.symm_apply_apply] using congrArg (fun z : ℚ => decide (z < v i g)) inputLow

end FairDivision.FE.MixedManna.Interval.BivaluedHighFlags
