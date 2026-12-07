import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBitQuery

/-! Polynomial bit programs for selecting extrema in the raw comparison table. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedBitExtrema
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming
open BivaluedBitQuery

def firstIndex (bits : List Bool) : ℕ := bits.findIdx id

abbrev Row := Input × ℕ
abbrev Candidate := ℕ × Row
abbrev Comparison := ℕ × Candidate

def rowCode : Row → List Bool := prodCode inputCode unaryCode
def candidateCode : Candidate → List Bool := prodCode unaryCode rowCode
def comparisonCode : Comparison → List Bool := prodCode unaryCode candidateCode

def better (top : Bool) (z : Comparison) : Bool :=
  let (h,g,x,i) := z
  let a := i*x.2.1+g
  let b := i*x.2.1+h
  let r := x.1+x.2.1+2
  flag (x,if top then (a,a,b,b,r) else (b,b,a,a,r))

def possible (top : Bool) (z : Candidate) : Bool :=
  let m := z.2.1.2.1
  decide (m ≤ firstIndex ((List.range m).map fun h => better top (h,z)))

def select (top : Bool) (z : Row) : ℕ :=
  let m := z.1.2.1
  let k := firstIndex ((List.range m).map fun g => possible top (g,z))
  if m ≤ k then 0 else k

private def restIndex (a : Bool × ℕ) : ℕ := if a.1 then 0 else a.2+1

private theorem indexBound (xs : List Bool) (k : ℕ) :
    xs.foldl (fun a b => restIndex (b,a)) k ≤ xs.length + k := by
  induction xs generalizing k with
  | nil => simp
  | cons b xs ih =>
    have h := ih (restIndex (b,k))
    cases b <;> simp [restIndex] at * <;> omega

noncomputable def indexProgram : Procedure (listCode boolCode) unaryCode firstIndex := by
  let step : Procedure (prodCode boolCode unaryCode) unaryCode restIndex :=
    (choose unarySuccessor (constant unaryCode unaryCode 0)).congrFun (fun _ => rfl)
  let fold := foldList false step Polynomial.X (by
    intro xs k i
    have h := indexBound (xs.take i) k
    have budget := list_length_le_code boolCode xs
    simp only [unaryCode,List.length_replicate,Polynomial.eval_X]
    simp only [List.length_take] at h
    omega)
  let reversed := listReverse boolCode false
  exact (fold.comp (reversed.pair (constant (listCode boolCode) unaryCode 0))).congrFun (by
    intro xs
    change xs.reverse.foldl (fun a b => restIndex (b,a)) 0 = xs.findIdx id
    rw [List.foldl_reverse]
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.foldr_cons, List.findIdx_cons,ih]
      cases b <;> rfl)

private noncomputable def betterP (top : Bool) : Procedure comparisonCode boolCode (better top) := by
  let h := first unaryCode candidateCode
  let c := second unaryCode candidateCode
  let g := (first unaryCode rowCode).comp c
  let row := (second unaryCode rowCode).comp c
  let x := (first inputCode unaryCode).comp row
  let i := (second inputCode unaryCode).comp row
  let n := (first unaryCode (prodCode unaryCode id)).comp x
  let m := ((first unaryCode id).comp (second unaryCode (prodCode unaryCode id))).comp x
  let origin := unaryMul.comp (i.pair m)
  let a := unaryAdd.comp (origin.pair g)
  let b := unaryAdd.comp (origin.pair h)
  let r := unaryAdd.comp ((unaryAdd.comp (n.pair m)).pair (constant comparisonCode unaryCode 2))
  cases top with
  | false => exact (flagProgram.comp (x.pair (b.pair (b.pair (a.pair (a.pair r)))))).congrFun (fun _ => rfl)
  | true => exact (flagProgram.comp (x.pair (a.pair (a.pair (b.pair (b.pair r)))))).congrFun (fun _ => rfl)

private noncomputable def rowSizeP : Procedure rowCode unaryCode (fun z => z.1.2.1) :=
  (first unaryCode id).comp ((second unaryCode (prodCode unaryCode id)).comp (first inputCode unaryCode))

private noncomputable def possibleP (top : Bool) : Procedure candidateCode boolCode (possible top) := by
  let m := rowSizeP.comp (second unaryCode rowCode)
  let queries := (tabulate false (f:=fun z h => better top (h,z)) (betterP top)).comp
    (m.pair (identity candidateCode))
  exact (unaryLe.comp (m.pair (indexProgram.comp queries))).congrFun (fun _ => rfl)

noncomputable def selectProgram (top : Bool) : Procedure rowCode unaryCode (select top) := by
  let m := rowSizeP
  let choices := (tabulate false (f:=fun z g => possible top (g,z)) (possibleP top)).comp
    (m.pair (identity rowCode))
  let k := indexProgram.comp choices
  let miss := unaryLe.comp (m.pair k)
  exact ((choose k (constant rowCode unaryCode 0)).comp (miss.pair (identity rowCode))).congrFun
    (fun _ => by simp [select,id])

theorem deployed (top : Bool) (o : OracleSpec.WordOracle) (z : Row) :
    (OracleSpec.BitCode.deploy (selectProgram top)).ComputesWithin o (rowCode z)
      (3*(selectProgram top).bound.eval (rowCode z).length+2*(rowCode z).length+2)
      (fun h out => h=[] ∧ out=unaryCode (select top z)) :=
  OracleSpec.BitCode.deploy_correct (selectProgram top) o z

end FairDivision.FE.MixedManna.Interval.BivaluedBitExtrema
