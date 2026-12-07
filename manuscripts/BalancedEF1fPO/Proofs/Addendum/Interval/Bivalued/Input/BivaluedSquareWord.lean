import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedMarketPacket
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedHighFlags
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedSlotIndex
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedSolver

/-! Serialize the actual compressed signed bivalued instance as a square assignment. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedSquareWord
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming
open BivaluedBitQuery

abbrev At := ℕ × Input
def atCode : At → List Bool := prodCode unaryCode inputCode

def permission (p : At) : Bool :=
  let (t,n,m,bits) := p
  let x : Input := (n,m,bits)
  let h := upperSize n m
  let k := BivaluedAssignmentTable.order n m
  let l := t/k
  let j := t%k
  let i := j/(2*h+1)
  let c := j%(2*h+1)
  if l < m then
    if c=0 then false else decide (decide (h ≤ c-1)=BivaluedHighFlags.high (l,i,x))
  else if l < m+n*(h+1) then decide ((l-m)/(h+1)=i) else decide (c=0)

def profit (p : At) : ℤ :=
  let (t,n,m,bits) := p
  let x : Input := (n,m,bits)
  let h := upperSize n m
  let k := BivaluedAssignmentTable.order n m
  let l := t/k
  let j := t%k
  let i := j/(2*h+1)
  let c := j%(2*h+1)
  if l < m then ((m*h+1 : ℕ):ℤ) *
    ((BivaluedBitGraph.labels x).getD i 0 + if BivaluedHighFlags.high (l,i,x) then (n+1:ℕ) else 0) -
    (if c=0 then 0 else 2*(((c-1)%h:ℕ):ℤ)+1)
  else 0

def data (x : Input) : BivaluedMarketPacket.Data :=
  let n := x.1
  let m := x.2.1
  let k := BivaluedAssignmentTable.order n m
  let R := BivaluedAssignmentTable.radius n m (BivaluedCostCompression.bound n (n+m+2)) (n+1)
  (k,R,(List.range (k*k)).map (fun t => permission (t,x)),(List.range (k*k)).map (fun t => profit (t,x)))

private noncomputable def nP : Procedure inputCode unaryCode Prod.fst := first unaryCode (prodCode unaryCode id)
private noncomputable def mP : Procedure inputCode unaryCode (fun x => x.2.1) :=
  (first unaryCode id).comp (second unaryCode (prodCode unaryCode id))
private noncomputable def hP : Procedure inputCode unaryCode (fun x => upperSize x.1 x.2.1) :=
  BivaluedUnaryDivision.upper.comp (nP.pair mP)
private noncomputable def widthP : Procedure inputCode unaryCode (fun x => 2*upperSize x.1 x.2.1+1) :=
  unarySuccessor.comp (unaryMul.comp ((constant inputCode unaryCode 2).pair hP))
private noncomputable def kP : Procedure inputCode unaryCode (fun x => BivaluedAssignmentTable.order x.1 x.2.1) :=
  unaryMul.comp (nP.pair widthP)
private noncomputable def scaleP : Procedure inputCode unaryCode (fun x => x.2.1*upperSize x.1 x.2.1+1) :=
  unarySuccessor.comp (unaryMul.comp (mP.pair hP))
private noncomputable def radiusP : Procedure inputCode unaryCode
    (fun x => BivaluedAssignmentTable.radius x.1 x.2.1 (BivaluedCostCompression.bound x.1 (x.1+x.2.1+2)) (x.1+1)) := by
  let r := unaryAdd.comp ((unaryAdd.comp (nP.pair mP)).pair (constant inputCode unaryCode 2))
  let d := unarySuccessor.comp nP
  let bound := unaryAdd.comp ((unaryMul.comp (d.pair (unaryMul.comp (nP.pair (unarySuccessor.comp r))))).pair nP)
  let part := unaryMul.comp (scaleP.pair (unaryAdd.comp (bound.pair d)))
  let twice := unaryMul.comp ((constant inputCode unaryCode 2).pair hP)
  exact unarySuccessor.comp (unaryAdd.comp (part.pair twice))
private noncomputable def xP : Procedure atCode inputCode Prod.snd := second unaryCode inputCode
private noncomputable def tP : Procedure atCode unaryCode Prod.fst := first unaryCode inputCode
private noncomputable def lP := BivaluedUnaryDivision.quotient.comp (tP.pair (kP.comp xP))
private noncomputable def jP := BivaluedUnaryDivision.remainder.comp (tP.pair (kP.comp xP))
private noncomputable def iP := BivaluedUnaryDivision.quotient.comp (jP.pair (widthP.comp xP))
private noncomputable def cP := BivaluedUnaryDivision.remainder.comp (jP.pair (widthP.comp xP))
private noncomputable def highP := BivaluedHighFlags.program.comp (lP.pair (iP.pair xP))
private noncomputable def offsetP := unarySub.comp (cP.pair (constant atCode unaryCode 1))
private noncomputable def outsideP := unaryLe.comp (cP.pair (constant atCode unaryCode 0))
private noncomputable def itemP := binaryLt.comp ((unaryToBits.comp lP).pair (unaryToBits.comp (mP.comp xP)))
private noncomputable def permissionP : Procedure atCode boolCode permission := by
  let m := mP.comp xP
  let hc := hP.comp xP
  let cls := unaryLe.comp (hc.pair offsetP)
  let same := (ofBool₂ boolCode (fun a b => decide (a=b))).comp (cls.pair highP)
  let item := (choose same (constant atCode boolCode false)).comp (outsideP.pair (identity atCode))
  let h1 := unarySuccessor.comp hc
  let limit := unaryAdd.comp (m.pair (unaryMul.comp ((nP.comp xP).pair h1)))
  let selector := binaryLt.comp ((unaryToBits.comp lP).pair (unaryToBits.comp limit))
  let priv := BivaluedUnaryDivision.quotient.comp ((unarySub.comp (lP.pair m)).pair h1)
  let privateMatch :=  PriceGame.Control.Native.natEqP.comp ((unaryToBits.comp priv).pair (unaryToBits.comp iP))
  let nonitem := (choose outsideP privateMatch).comp (selector.pair (identity atCode))
  exact ((choose nonitem item).comp (itemP.pair (identity atCode))).congrFun (by
    intro z
    simp [permission,id])
private noncomputable def profitP : Procedure atCode intCode profit := by
  let ii := natToInt.comp unaryToBits
  let zero := constant atCode intCode 0
  let labels := BivaluedBitGraph.labelsProgram.comp xP
  let label := (listGet intCode 0).comp ((unaryToBits.comp iP).pair labels)
  let adjust := ii.comp (unarySuccessor.comp (nP.comp xP))
  let offset := (choose zero adjust).comp (highP.pair (identity atCode))
  let primary := intMul.comp ((ii.comp (scaleP.comp xP)).pair (intAdd.comp (label.pair offset)))
  let rank := BivaluedUnaryDivision.remainder.comp (offsetP.pair (hP.comp xP))
  let cost := intAdd.comp ((intMul.comp ((constant atCode intCode 2).pair (ii.comp rank))).pair (constant atCode intCode 1))
  let debit := (choose cost zero).comp (outsideP.pair (identity atCode))
  let edge := intSub.comp (primary.pair debit)
  exact ((choose zero edge).comp (itemP.pair (identity atCode))).congrFun (by
    intro z
    simp [profit,id,List.getD_eq_getElem?_getD])

noncomputable def program : Procedure inputCode BivaluedMarketPacket.code data := by
  let count := unaryMul.comp (kP.pair kP)
  let av := (tabulate false (f:=fun x t => permission (t,x)) permissionP).comp (count.pair (identity inputCode))
  let profits := (tabulate (0:ℤ) (f:=fun x t => profit (t,x)) profitP).comp (count.pair (identity inputCode))
  exact (kP.pair (radiusP.pair (av.pair profits))).congrFun (fun _ => rfl)

private def permitted (x : Input) : BivaluedSlotIndex.LeftKind → BivaluedSlotIndex.RightKind → Bool
  | .inl g, (i,s) => s.elim false (fun a => decide (a.1=BivaluedHighFlags.high (g,i,x)))
  | .inr (some l), (i,_) => decide (l=i)
  | .inr none, (_,s) => s.isNone

private def worth (x : Input) : BivaluedSlotIndex.LeftKind → BivaluedSlotIndex.RightKind → ℤ
  | .inl g, (i,s) => ((x.2.1*upperSize x.1 x.2.1+1:ℕ):ℤ) *
      ((BivaluedBitGraph.labels x).getD i 0 + if BivaluedHighFlags.high (g,i,x) then (x.1+1:ℕ) else 0) -
      s.elim 0 (fun a => 2*(a.2:ℤ)+1)
  | .inr _, _ => 0

private theorem numeric {k : ℕ} (l j : Fin k) :
    (l.val*k+j.val)/k=l.val ∧ (l.val*k+j.val)%k=j.val := by
  have eq : l.val*k+j.val=j.val+k*l.val := by ring
  rw [eq,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

private theorem formulas (x : Input) (l j : Fin (BivaluedAssignmentTable.order x.1 x.2.1)) :
    let t := l.val*BivaluedAssignmentTable.order x.1 x.2.1+j.val
    let a := BivaluedSlotIndex.left x.1 x.2.1 l.val
    let b := BivaluedSlotIndex.right x.1 x.2.1 j.val
    permission (t,x)=permitted x a b ∧ profit (t,x)=worth x a b := by
  rcases x with ⟨n,m,bits⟩
  simp only [permission,profit,BivaluedSlotIndex.left,BivaluedSlotIndex.right,numeric l j]
  split_ifs <;> simp_all [permitted,worth]
  by_cases le : upperSize n m ≤ j.val % (2*upperSize n m+1)-1 <;> simp [le,Nat.lt_of_not_ge,Nat.not_lt_of_ge]

private theorem flat_eq {α : Type} {k : ℕ} (φ : ℕ → α) (f : Fin k → Fin k → α)
    (h : ∀ i j : Fin k, φ (i.val*k+j.val)=f i j) :
    (List.range (k*k)).map φ=BivaluedMarketPacket.flat f := by
  apply List.ext_getElem <;> simp [BivaluedMarketPacket.flat]
  intro t ht
  let z : Fin (k*k) := ⟨t,ht⟩
  let ij : Fin k × Fin k := finProdFinEquiv.symm z
  have addr : ij.1.val*k+ij.2.val=t := by
    calc
      _ = (finProdFinEquiv ij).val := by change _=ij.2.val+k*ij.1.val;ring
      _ = _ := congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
  change φ t=f ij.1 ij.2
  exact (congrArg φ addr.symm).trans (h ij.1 ij.2)

theorem data_correct {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℚ) :
    let H := BivaluedSolution.highItems v
    let t := BivaluedCostCompression.compress (BivaluedSolver.intercept v) (n+m+2)
    let R := BivaluedAssignmentTable.radius n m (BivaluedCostCompression.bound n (n+m+2)) (n+1)
    data (BivaluedBitGraphCorrect.packet v) =
      (BivaluedAssignmentTable.order n m,R,
        BivaluedMarketPacket.flat (BivaluedAssignmentTable.allowedTable hn H),
        BivaluedMarketPacket.flat (BivaluedAssignmentTable.weightTable hn H t (n+1))) := by
  let x := BivaluedBitGraphCorrect.packet v
  let H := BivaluedSolution.highItems v
  let t := BivaluedCostCompression.compress (BivaluedSolver.intercept v) (n+m+2)
  let k := BivaluedAssignmentTable.order n m
  have edge (l j : Fin k) :
      permission (l.val*k+j.val,x)=BivaluedAssignmentTable.allowedTable hn H l j ∧
      profit (l.val*k+j.val,x)=BivaluedAssignmentTable.weightTable hn H t (n+1) l j := by
    have eq : permission (l.val*k+j.val,x)=permitted x (BivaluedSlotIndex.left n m l.val)
        (BivaluedSlotIndex.right n m j.val) ∧
      profit (l.val*k+j.val,x)=worth x (BivaluedSlotIndex.left n m l.val) (BivaluedSlotIndex.right n m j.val) :=
      formulas x l j
    obtain ⟨a,rfl⟩ := (BivaluedAssignmentTable.leftCode hn m).surjective l
    obtain ⟨b,rfl⟩ := (BivaluedAssignmentTable.rightCode n m).surjective j
    rw [eq.1,eq.2]
    rw [BivaluedSlotIndex.left_correct hn a,BivaluedSlotIndex.right_correct b]
    have label (i : Fin n) : (BivaluedBitGraph.labels x).getD i.val 0=(t i:ℤ) :=
      BivaluedBitGraphCorrect.labels_correct v hm i
    have high (i : Fin n) (g : Fin m) : BivaluedHighFlags.high (g.val,i.val,x)=decide (g ∈ H i) :=
      BivaluedHighFlags.correct v i g
    have hnX : x.1=n := rfl
    have hmX : x.2.1=m := rfl
    rcases a with g|⟨l,s⟩|d <;> rcases b with ⟨i,_|⟨bit,rank⟩⟩ <;>
      simp [permitted,worth,BivaluedAssignmentTable.allowedTable,BivaluedAssignmentTable.weightTable,
        BivaluedAssignment.Allowed,BivaluedAssignmentTable.edge,BivaluedAssignment.slotCost,high,label,Fin.ext_iff,hnX,hmX] <;>
      simp_all only [List.getD_eq_getElem?_getD,true_or]
  have av := flat_eq (fun i => permission (i,x)) _ (fun i j => (edge i j).1)
  have pay := flat_eq (fun i => profit (i,x)) _ (fun i j => (edge i j).2)
  change (_,_,_,_) = (_,_,_,_)
  exact congrArg (fun z => (k,BivaluedAssignmentTable.radius n m (BivaluedCostCompression.bound n (n+m+2)) (n+1),z))
    (Prod.ext av pay)

end FairDivision.FE.MixedManna.Interval.BivaluedSquareWord
