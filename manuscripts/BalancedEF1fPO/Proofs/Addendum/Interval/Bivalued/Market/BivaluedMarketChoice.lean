import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedMarketFlow
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBitExtrema
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedMatchingSolver

/-! First selected real option in a positive assignment-market row. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedMarketChoice
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming
open PriceGame.Market

abbrev Row := ℕ × (ℕ × List ℕ)
def code : Row → List Bool := prodCode unaryCode (prodCode unaryCode (listCode Nat.bits))

def active (p : ℕ × Row) : Bool :=
  let (j,k,i,f) := p
  decide (0 < FlowMachine.Rows.read 0 f (i*(k+1)+(j+1)))

def column (z : Row) : ℕ :=
  let pos := BivaluedBitExtrema.firstIndex ((List.range z.1).map fun j => active (j,z))
  if z.1 ≤ pos then z.2.1 else pos

private noncomputable def activeP : Procedure (prodCode unaryCode code) boolCode active := by
  let natList := listCode Nat.bits
  let restCode := prodCode unaryCode natList
  let q := second unaryCode code
  let j := first unaryCode code
  let k := (first unaryCode restCode).comp q
  let rest := (second unaryCode restCode).comp q
  let i := (first unaryCode natList).comp rest
  let flow := (second unaryCode natList).comp rest
  let row := unaryMul.comp (i.pair (unarySuccessor.comp k))
  let cellIndex := unaryAdd.comp (row.pair (unarySuccessor.comp j))
  let flowValue := (listGet Nat.bits 0).comp ((unaryToBits.comp cellIndex).pair flow)
  exact (binaryLt.comp ((constant (prodCode unaryCode code) Nat.bits 0).pair flowValue)).congrFun
    (fun _ => rfl)

noncomputable def program : Procedure code unaryCode column := by
  let k := first unaryCode (prodCode unaryCode (listCode Nat.bits))
  let i := (first unaryCode (listCode Nat.bits)).comp (second unaryCode (prodCode unaryCode (listCode Nat.bits)))
  let flags := (tabulate false (f:=fun z j => active (j,z)) activeP).comp (k.pair (identity code))
  let pos := BivaluedBitExtrema.indexProgram.comp flags
  let miss := unaryLe.comp (k.pair pos)
  exact ((choose pos i).comp (miss.pair (identity code))).congrFun (by intro z; simp [column,id])

theorem column_correct {k : ℕ} (av : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ)
    (R : ℕ) (i : Fin k) :
    let I := BivaluedMatchingSolver.market av w R
    column (k,i.val,BivaluedMarketFlow.run (InitializeMachine.typed I 1 (fun _ => 1))) =
      (BivaluedMatchingSolver.choice av w R i).val := by
  let I := BivaluedMatchingSolver.market av w R
  let f := (I.solve (fun _ => 1)).flow
  let row := finSumFinEquiv (.inl i : Fin k ⊕ Fin k)
  let z : Row := (k,i.val,BivaluedMarketFlow.run (InitializeMachine.typed I 1 (fun _ => 1)))
  let predicate (j : Fin k) := decide (0 < f row (some j))
  have cell_eq (j : Fin k) : active (j.val,z) = predicate j := by
    apply congrArg (fun t : ℕ => decide (0 < t))
    simpa [z,row,finSumFinEquiv,finSuccEquiv_symm_some,Fin.val_succ] using
      BivaluedMarketFlow.cell I row (some j)
  have range_eq : (List.range k).map (fun j => active (j,z)) = (List.finRange k).map predicate := by
    apply List.ext_getElem <;> simp
    intro j hj
    exact cell_eq ⟨j,hj⟩
  change (if k ≤ BivaluedBitExtrema.firstIndex ((List.range k).map (fun j => active (j,z))) then i.val else _) =
    (((List.finRange k).find? predicate).getD i).val
  rw [range_eq]
  simp only [BivaluedBitExtrema.firstIndex,List.findIdx_map,Function.comp_def,id,List.find?_eq_getElem?_findIdx]
  by_cases found : (List.finRange k).findIdx predicate < k
  · have h : (List.finRange k).findIdx predicate < (List.finRange k).length := by simpa using found
    simp [Nat.not_le.mpr found,List.getElem?_eq_getElem h]
  · simp [Nat.le_of_not_gt found]

theorem deployed (o : OracleSpec.WordOracle) (z : Row) :
    (OracleSpec.BitCode.deploy program).ComputesWithin o (code z)
      (3*program.bound.eval (code z).length+2*(code z).length+2)
      (fun h out => h=[] ∧ out=unaryCode (column z)) := by
  exact OracleSpec.BitCode.deploy_correct program o z

end FairDivision.FE.MixedManna.Interval.BivaluedMarketChoice
