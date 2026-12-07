import OAI.Optimization.LinearProgramming.PriceGame.MarketBitStackTable
import OAI.Computability.QuantumFactoring.BitStackUnary

/-! A finite bit-stack program for reading the signed comparison table. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedBitQuery
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming

abbrev Input := ℕ × (ℕ × List Bool)
abbrev Query := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))
abbrev Request := Input × Query

def inputCode : Input → List Bool := prodCode unaryCode (prodCode unaryCode id)
def queryCode : Query → List Bool :=
  prodCode unaryCode (prodCode unaryCode (prodCode unaryCode (prodCode unaryCode unaryCode)))
def requestCode : Request → List Bool := prodCode inputCode queryCode

def address (z : Request) : ℕ :=
  let n := z.1.1
  let m := z.1.2.1
  let N := n*m
  let q := z.2
  (((q.1*N+q.2.1)*N+q.2.2.1)*N+q.2.2.2.1)*(2*(n+m+2)+1)+q.2.2.2.2

def flag (z : Request) : Bool := (z.1.2.2.drop (address z)).headD false

private theorem tails (xs : List Bool) (i : ℕ) : List.tail^[i] xs=xs.drop i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,List.drop_add_one_eq_tail_drop]

private noncomputable def readP : Procedure (prodCode unaryCode (id : List Bool → List Bool)) boolCode
    (fun z => (z.2.drop z.1).headD false) := by
  let dropP := Procedure.tail.iterate Polynomial.X (by
    intro n xs i hi
    rw [tails]
    simp [id_eq,Polynomial.eval_X]
    omega)
  exact (Procedure.head.comp dropP).congrFun (fun z => by simp [id,Function.comp_def,tails])

noncomputable def flagProgram : Procedure requestCode boolCode flag := by
  let raw : List Bool → List Bool := id
  let s2 := prodCode unaryCode unaryCode
  let s3 := prodCode unaryCode s2
  let s4 := prodCode unaryCode s3
  let input := first inputCode queryCode
  let q := second inputCode queryCode
  let n := (first unaryCode (prodCode unaryCode raw)).comp input
  let rest := (second unaryCode (prodCode unaryCode raw)).comp input
  let m := (first unaryCode raw).comp rest
  let bits := (second unaryCode raw).comp rest
  let a := (first unaryCode s4).comp q
  let bcds := (second unaryCode s4).comp q
  let b := (first unaryCode s3).comp bcds
  let cds := (second unaryCode s3).comp bcds
  let c := (first unaryCode s2).comp cds
  let ds := (second unaryCode s2).comp cds
  let d := (first unaryCode unaryCode).comp ds
  let s := (second unaryCode unaryCode).comp ds
  let two := constant requestCode unaryCode 2
  let one := constant requestCode unaryCode 1
  let N := unaryMul.comp (n.pair m)
  let radius := unaryAdd.comp ((unaryAdd.comp (n.pair m)).pair two)
  let shifts := unaryAdd.comp ((unaryMul.comp (two.pair radius)).pair one)
  let ab := unaryAdd.comp ((unaryMul.comp (a.pair N)).pair b)
  let abc := unaryAdd.comp ((unaryMul.comp (ab.pair N)).pair c)
  let abcd := unaryAdd.comp ((unaryMul.comp (abc.pair N)).pair d)
  let pos := unaryAdd.comp ((unaryMul.comp (abcd.pair shifts)).pair s)
  exact (readP.comp (pos.pair bits)).congrFun (fun _ => rfl)

theorem deployed (o : OracleSpec.WordOracle) (z : Request) :
    (OracleSpec.BitCode.deploy flagProgram).ComputesWithin o (requestCode z)
      (3*flagProgram.bound.eval (requestCode z).length+2*(requestCode z).length+2)
      (fun h out => h=[] ∧ out=boolCode (flag z)) :=
  OracleSpec.BitCode.deploy_correct flagProgram o z

end FairDivision.FE.MixedManna.Interval.BivaluedBitQuery
