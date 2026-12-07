import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedMarketFlow
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedMatchingSolver
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedUnaryDivision

/-! Dense bit serialization of the positive and negative rows of the assignment market. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedMarketPacket
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open OAI.Optimization.LinearProgramming
open PriceGame.Market

abbrev Data := ℕ × (ℕ × (List Bool × List ℤ))
def code : Data → List Bool := prodCode unaryCode (prodCode unaryCode (prodCode (listCode boolCode) (listCode intCode)))
abbrev At := ℕ × Data
def atCode : At → List Bool := prodCode unaryCode code

def allowed (p : At) : Bool :=
  let (t,k,_,a,_) := p
  let i := t/(k+1)
  let o := t%(k+1)
  if o=0 then true else if i<k then FlowMachine.Rows.read false a (i*k+(o-1)) else decide (i-k+1=o)

def price (p : At) : ℚ :=
  let (t,k,R,_,w) := p
  let i := t/(k+1)
  let o := t%(k+1)
  if o=0 then 0 else if i<k then ((BivaluedMatchingSolver.bonus k R+FlowMachine.Rows.read 0 w (i*k+(o-1)) : ℤ):ℚ) else 0

def packet (z : Data) : InitializeMachine.Input :=
  let k := z.1
  let rows := List.range (k+k)
  let cells := List.range ((k+k)*(k+1))
  ((1,rows.map fun _ => 1),k+1,rows.map (fun i => decide (i<k)),
    cells.map (fun t => allowed (t,z)),cells.map (fun t => price (t,z)))

def flat {α : Type} {k : ℕ} (w : Fin k → Fin k → α) : List α :=
  List.ofFn (fun t : Fin (k*k) => let ix := finProdFinEquiv.symm t; w ix.1 ix.2)

private abbrev tableCode := prodCode (listCode boolCode) (listCode intCode)
private abbrev tailCode := prodCode unaryCode tableCode
private noncomputable def kP : Procedure code unaryCode Prod.fst := first unaryCode tailCode
private noncomputable def dataP : Procedure atCode code Prod.snd := second unaryCode code
private noncomputable def iP : Procedure atCode unaryCode (fun p : At => p.1/(p.2.1+1)) :=
  BivaluedUnaryDivision.quotient.comp ((first unaryCode code).pair (unarySuccessor.comp (kP.comp dataP)))
private noncomputable def oP : Procedure atCode unaryCode (fun p : At => p.1%(p.2.1+1)) :=
  BivaluedUnaryDivision.remainder.comp ((first unaryCode code).pair (unarySuccessor.comp (kP.comp dataP)))
private noncomputable def indexP : Procedure atCode Nat.bits
    (fun p : At => p.1/(p.2.1+1)*p.2.1+(p.1%(p.2.1+1)-1)) := by
  let one := constant atCode unaryCode 1
  exact unaryToBits.comp (unaryAdd.comp ((unaryMul.comp (iP.pair (kP.comp dataP))).pair (unarySub.comp (oP.pair one))))
private noncomputable def sideP : Procedure atCode boolCode (fun p : At => decide (p.1/(p.2.1+1)<p.2.1)) :=
  binaryLt.comp ((unaryToBits.comp iP).pair (unaryToBits.comp (kP.comp dataP)))
private noncomputable def outP : Procedure atCode boolCode (fun p : At => decide (p.1%(p.2.1+1)=0)) :=
  (unaryLe.comp (oP.pair (constant atCode unaryCode 0))).congrFun (by intro p; simp)
private noncomputable def allowedP : Procedure atCode boolCode allowed := by
  let t := (second unaryCode tailCode).comp dataP
  let a := (first (listCode boolCode) (listCode intCode)).comp ((second unaryCode tableCode).comp t)
  let av := (listGet boolCode false).comp (indexP.pair a)
  let lhs := unarySuccessor.comp (unarySub.comp (iP.pair (kP.comp dataP)))
  let eq := PriceGame.Control.Native.natEqP.comp ((unaryToBits.comp lhs).pair (unaryToBits.comp oP))
  let inner := (choose eq av).comp (sideP.pair (identity atCode))
  exact ((choose inner (constant atCode boolCode true)).comp (outP.pair (identity atCode))).congrFun
    (by intro p; simp [allowed,id,FlowMachine.Rows.read])
private noncomputable def priceP : Procedure atCode ratCode price := by
  let t := (second unaryCode tailCode).comp dataP
  let r := (first unaryCode tableCode).comp t
  let w := (second (listCode boolCode) (listCode intCode)).comp ((second unaryCode tableCode).comp t)
  let wt := (listGet intCode 0).comp (indexP.pair w)
  let z := natToInt.comp unaryToBits
  let bonus := intAdd.comp ((intMul.comp ((intMul.comp ((constant atCode intCode 2).pair (z.comp (kP.comp dataP)))).pair (z.comp r))).pair (constant atCode intCode 1))
  let pay := intToRat.comp (intAdd.comp (bonus.pair wt))
  let zero := constant atCode ratCode 0
  let inner := (choose zero pay).comp (sideP.pair (identity atCode))
  exact ((choose inner zero).comp (outP.pair (identity atCode))).congrFun (by
    intro p
    simp [price,BivaluedMatchingSolver.bonus,id,FlowMachine.Rows.read])

noncomputable def program : Procedure code InitializeMachine.inputCode packet := by
  let options := unarySuccessor.comp kP
  let rows := unaryAdd.comp (kP.pair kP)
  let cells := unaryMul.comp (rows.pair options)
  let flags := (tabulate false (f:=fun z t => allowed (t,z)) allowedP).comp (cells.pair (identity code))
  let prices := (tabulate (0:ℚ) (f:=fun z t => price (t,z)) priceP).comp (cells.pair (identity code))
  let positive := binaryLt.comp ((unaryToBits.comp (first unaryCode code)).pair (unaryToBits.comp (kP.comp dataP)))
  let signs := (tabulate false (f:=fun z i => decide (i<z.1)) positive).comp (rows.pair (identity code))
  let unit := (tabulate (0:ℚ) (f:=fun _ _ => (1:ℚ)) (constant atCode ratCode 1)).comp (rows.pair (identity code))
  exact (((constant code Nat.bits 1).pair unit).pair (options.pair (signs.pair (flags.pair prices)))).congrFun (fun _ => rfl)

private theorem flat_read {α : Type} {k : ℕ} (d : α) (f : Fin k → Fin k → α) (i j : Fin k) :
    FlowMachine.Rows.read d (flat f) (i.val*k+j.val) = f i j := by
  let t : Fin (k*k) := finProdFinEquiv (i,j)
  have addr : i.val*k+j.val=t.val := by change _=j.val+k*i.val; ring
  rw [addr]
  exact (FlowMachine.Rows.read_ofFn d _ t).trans (by simp [t])

private theorem rows_eq {α : Type} {k : ℕ} {f : ℕ → α} {g : Fin k → α} (eq : ∀ i : Fin k, f i.val=g i) :
    (List.range k).map f=List.ofFn g := by
  apply List.ext_getElem <;> simp
  intro i hi
  exact eq ⟨i,hi⟩

private theorem table_eq {α : Type} {k l : ℕ} {f : ℕ → α} {g : Fin l → Option (Fin k) → α}
    (eq : ∀ e o, f (FlowMachine.cellIndex e o)=g e o) :
    (List.range (l*(k+1))).map f=FlowMachine.packedCells g := by
  apply rows_eq
  intro t
  let z := (FlowMachine.cellEquiv l k).symm t
  have inv : FlowMachine.cellIndex z.1 z.2=t.val := congrArg Fin.val ((FlowMachine.cellEquiv l k).apply_symm_apply t)
  exact inv ▸ eq z.1 z.2

private theorem coordinates {k l : ℕ} (e : Fin l) (o : Option (Fin k)) :
    FlowMachine.cellIndex e o / (k+1)=e.val ∧
    FlowMachine.cellIndex e o % (k+1)=((finSuccEquiv k).symm o).val := by
  let j := (finSuccEquiv k).symm o
  have addr : FlowMachine.cellIndex e o = j.val+(k+1)*e.val := by
    rw [FlowMachine.cellIndex_row_major]; dsimp [j]; ring
  rw [addr,Nat.add_mul_div_left _ _ (Nat.succ_pos k),Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

theorem typed_correct {k : ℕ} (a : Fin k → Fin k → Bool) (w : Fin k → Fin k → ℤ) (R : ℕ) :
    packet (k,R,flat a,flat w) =
      InitializeMachine.typed (BivaluedMatchingSolver.market a w R) 1 (fun _ => 1) := by
  let z : Data := (k,R,flat a,flat w)
  let I := BivaluedMatchingSolver.market a w R
  have sizes : (List.range (k+k)).map (fun _ => (1:ℚ)) = List.ofFn (fun _ : Fin (k+k) => (1:ℚ)) :=
    rows_eq (fun _ => rfl)
  have signs : (List.range (k+k)).map (fun e => decide (e<k))=List.ofFn I.positive := by
    apply rows_eq
    intro e
    obtain ⟨e,rfl⟩ := finSumFinEquiv.surjective e
    cases e with
    | inl i => simp [I,BivaluedMatchingSolver.market,i.isLt,finSumFinEquiv]
    | inr i =>
        simp only [I,BivaluedMatchingSolver.market,Equiv.symm_apply_apply,Sum.elim_inr]
        simp [finSumFinEquiv]
  have av : (List.range ((k+k)*(k+1))).map (fun t => allowed (t,z)) =
      FlowMachine.packedCells (fun e o => o.elim true (I.available e)) := by
    apply table_eq
    intro e o
    simp only [z,allowed,coordinates e o]
    obtain ⟨e,rfl⟩ := finSumFinEquiv.surjective e
    cases e with
    | inl i => cases o <;> simp [I,BivaluedMatchingSolver.market,finSumFinEquiv,i.isLt,flat_read]
    | inr i => cases o <;> simp only [I,BivaluedMatchingSolver.market,Option.elim,Equiv.symm_apply_apply,Sum.elim_inr] <;>
        simp [finSumFinEquiv,Fin.ext_iff]
  have pri : (List.range ((k+k)*(k+1))).map (fun t => price (t,z)) =
      FlowMachine.packedCells (bid I.intercept) := by
    apply table_eq
    intro e o
    simp only [z,price,coordinates e o]
    obtain ⟨e,rfl⟩ := finSumFinEquiv.surjective e
    cases e with
    | inl i => cases o <;> simp [I,BivaluedMatchingSolver.market,finSumFinEquiv,i.isLt,flat_read,bid]
    | inr i => cases o <;> simp only [I,BivaluedMatchingSolver.market,bid,Equiv.symm_apply_apply,Sum.elim_inr] <;>
        simp [finSumFinEquiv]
  change ((1,_),k+1,_,_,_)=((1,_),k+1,_,_,_)
  rw [sizes,signs,av,pri]

theorem deployed (o : OracleSpec.WordOracle) (z : Data) :
    (OracleSpec.BitCode.deploy program).ComputesWithin o (code z)
      (3*program.bound.eval (code z).length+2*(code z).length+2)
      (fun h out => h=[] ∧ out=InitializeMachine.inputCode (packet z)) := by
  exact OracleSpec.BitCode.deploy_correct program o z

end FairDivision.FE.MixedManna.Interval.BivaluedMarketPacket
