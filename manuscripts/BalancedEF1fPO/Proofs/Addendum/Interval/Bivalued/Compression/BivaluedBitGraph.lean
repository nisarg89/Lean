import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBitExtrema
import OAI.Optimization.LinearProgramming.PriceGame.LearningGenerationCost

/-! Serialization of the full threshold graph and its bounded Bellman computation. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedBitGraph
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming
open PriceGame.Market.GridMachine
open BivaluedBitQuery

abbrev Context := ℕ × (ℕ × (ℕ × Input))
def ctxCode : Context → List Bool := prodCode unaryCode (prodCode unaryCode (prodCode unaryCode inputCode))

def radius (x : Input) := x.1+x.2.1+2

def threshold (z : Context) : Bool :=
  let (s,i,j,x) := z
  let a (k : ℕ) (top : Bool) := k*x.2.1+BivaluedBitExtrema.select top (x,k)
  flag (x,a i false,a i true,a j false,a j true,s)

def arc (z : Context) : Table.Arc :=
  let (s,i,j,x) := z
  if !(threshold (2*radius x-s,j,i,x)) then
    ((i,((x.1+1:ℕ):ℤ)*((s:ℤ)-(radius x:ℤ)) + if threshold z then 1 else 0),0)
  else ((j,0),0)

def row (z : ℕ × Input) : Table.Row :=
  let (j,x) := z
  (0,((j,0),0)::(List.range x.1).flatMap fun i =>
    (List.range (2*radius x+1)).map fun s => arc (s,i,j,x))

def graph (x : Input) : Table.Graph := (List.range x.1).map fun j => row (j,x)

def rounds (x : Input) := x.1*((x.1+1)*(x.1*(radius x+1))+x.1)

def labels (x : Input) : List ℤ :=
  (Table.solve (rounds x,graph x)).map fun a => a.1.1

private noncomputable def nP : Procedure inputCode unaryCode Prod.fst :=
  first unaryCode (prodCode unaryCode id)

private noncomputable def mP : Procedure inputCode unaryCode (fun x => x.2.1) :=
  (first unaryCode id).comp (second unaryCode (prodCode unaryCode id))

private noncomputable def radiusP : Procedure inputCode unaryCode radius :=
  (unaryAdd.comp ((unaryAdd.comp (nP.pair mP)).pair (constant inputCode unaryCode 2))).congrFun (fun _ => rfl)

private noncomputable def extP (top : Bool) : Procedure (prodCode unaryCode inputCode) unaryCode
    (fun z => z.1*z.2.2.1 + BivaluedBitExtrema.select top (z.2,z.1)) := by
  let k := first unaryCode inputCode
  let x := second unaryCode inputCode
  let item := (BivaluedBitExtrema.selectProgram top).comp (x.pair k)
  exact (unaryAdd.comp ((unaryMul.comp (k.pair (mP.comp x))).pair item)).congrFun (fun _ => rfl)

private noncomputable def thresholdP : Procedure ctxCode boolCode threshold := by
  let eRow := prodCode unaryCode inputCode
  let ePair := prodCode unaryCode eRow
  let s := first unaryCode ePair
  let p := second unaryCode ePair
  let i := (first unaryCode eRow).comp p
  let q := (second unaryCode eRow).comp p
  let x := (second unaryCode inputCode).comp q
  let u := i.pair x
  let a := (extP false).comp u
  let b := (extP true).comp u
  let c := (extP false).comp q
  let d := (extP true).comp q
  exact (flagProgram.comp (x.pair (a.pair (b.pair (c.pair (d.pair s)))))).congrFun (fun _ => rfl)

private noncomputable def arcP : Procedure ctxCode Table.arcCode arc := by
  let er := prodCode unaryCode inputCode
  let ep := prodCode unaryCode er
  let s := first unaryCode ep
  let p := second unaryCode ep
  let i := (first unaryCode er).comp p
  let q := (second unaryCode er).comp p
  let j := (first unaryCode inputCode).comp q
  let x := (second unaryCode inputCode).comp q
  let n := nP.comp x
  let r := radiusP.comp x
  let ii := natToInt.comp unaryToBits
  let shifts := unaryAdd.comp (r.pair r)
  let rev := unarySub.comp (shifts.pair s)
  let reverseFlag := thresholdP.comp (rev.pair (j.pair (i.pair x)))
  let scale := ii.comp (unarySuccessor.comp n)
  let difference := intSub.comp ((ii.comp s).pair (ii.comp r))
  let bonus := (ofBool intCode (fun b => if b then (1:ℤ) else 0)).comp thresholdP
  let gain := intAdd.comp ((intMul.comp (scale.pair difference)).pair bonus)
  let zero := constant ctxCode Nat.bits 0
  let move := ((unaryToBits.comp i).pair gain).pair zero
  let stay := ((unaryToBits.comp j).pair (constant ctxCode intCode 0)).pair zero
  exact ((choose move stay).comp (reverseFlag.pair (identity ctxCode))).congrFun
    (by intro z; rcases z with ⟨s,i,j,x⟩
        change (if threshold (radius x+radius x-s,j,i,x) then _ else _) = _
        rw [← two_mul]
        cases h : threshold (2*radius x-s,j,i,x) <;> simp [arc,h,id])

private noncomputable def rowP : Procedure (prodCode unaryCode inputCode) Table.rowCode row := by
  let er := prodCode unaryCode inputCode
  let ep := prodCode unaryCode er
  let j := first unaryCode inputCode
  let x := second unaryCode inputCode
  let en := nP.comp x
  let eachX := x.comp (second unaryCode er)
  let r := radiusP.comp eachX
  let shifts := unarySuccessor.comp (unaryAdd.comp (r.pair r))
  let block := (tabulate Table.zeroArc (f:=fun q s => arc (s,q)) arcP).comp
    (shifts.pair (identity ep))
  let blocks := (tabulate ([] : List Table.Arc)
    (f:=fun z i => (List.range (radius z.2+radius z.2+1)).map fun s => arc (s,i,z))
    block).comp (en.pair (identity er))
  let edges := (PriceGame.Learning.GenerationCost.flattenP Table.arcCode Table.zeroArc).comp blocks
  let idle := ((unaryToBits.comp j).pair (constant er intCode 0)).pair (constant er Nat.bits 0)
  let all := (listCons Table.arcCode).comp (idle.pair edges)
  exact ((constant er intCode 0).pair all).congrFun (by
    intro z
    rcases z with ⟨j,x⟩
    simp [row, List.flatMap_def, two_mul, id])

noncomputable def graphProgram : Procedure inputCode Table.graphCode graph :=
  ((tabulate Table.zeroRow (f:=fun x j => row (j,x)) rowP).comp
    (nP.pair (identity inputCode))).congrFun (fun _ => rfl)

noncomputable def labelsProgram : Procedure inputCode (listCode intCode) labels := by
  let n := nP
  let r := radiusP
  let span := unaryMul.comp (n.pair (unarySuccessor.comp r))
  let cap := unaryAdd.comp ((unaryMul.comp ((unarySuccessor.comp n).pair span)).pair n)
  let count := unaryMul.comp (n.pair cap)
  let table := Table.solveProgram.comp (count.pair graphProgram)
  let key := first keyCode Table.routeCode
  let score := (first intCode intCode).comp key
  let scores := listMap Table.zeroItem (0:ℤ) score
  exact (scores.comp table).congrFun (fun _ => rfl)

theorem deployed (o : OracleSpec.WordOracle) (x : Input) :
    (OracleSpec.BitCode.deploy labelsProgram).ComputesWithin o (inputCode x)
      (3*labelsProgram.bound.eval (inputCode x).length+2*(inputCode x).length+2)
      (fun h out => h=[] ∧ out=listCode intCode (labels x)) :=
  OracleSpec.BitCode.deploy_correct labelsProgram o x

end FairDivision.FE.MixedManna.Interval.BivaluedBitGraph
