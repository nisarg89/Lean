import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedFramedInput
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedNativePorts
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBitAllocation
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedOwnerBuffer
import OAI.Optimization.LinearProgramming.RAM.CallableDecision
import OAI.Optimization.LinearProgramming.RAM.CallableLocal
import OAI.Optimization.LinearProgramming.RAM.CallableControl

/-! Addendum A4. Each rational valuation row may contain at most two entries,
with independent signs and levels between agents. All intermediate scalar
registers of the actual fixed arithmetic program have polynomial bit length. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval

open OAI.Optimization.LinearProgramming

def PersonalizedBivalued {n m : ℕ} (v : Fin n → Fin m → ℚ) : Prop :=
  ∀ i, ∃ a b : ℚ, ∀ g, v i g = a ∨ v i g = b

/-- Input scalar registers contain the rational values in row-major order.
The address bank begins with the dimensions only. -/
def valueScalars {n m : ℕ} (v : Fin n → Fin m → ℚ) : List ℚ :=
  (List.ofFn fun i => List.ofFn (v i)).flatten

namespace BivaluedExecution
open RAM RAM.Callable BitRAM OracleSpec
open EF1FPO.V5NativeCallback EF1FPO.V5RamSize
open OAI.ExactQuantumFactoring.BitStackProgram Procedure
open Polynomial

attribute [local irreducible] BivaluedBitAllocation.program

@[irreducible] noncomputable def controller : BitProgram := BitCode.deploy BivaluedBitAllocation.program
noncomputable def beforeOwners : Fragment := .seq (.ofBlock BivaluedFramedInput.block)
  (.seq (.ofBlock BivaluedNativePorts.block) (BivaluedNativeController.run controller))

private theorem valueScalars_eq {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    valueScalars v = List.ofFn (BivaluedDenseTable.flat v) := by
    rw [valueScalars,List.ofFn_mul]
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext g
    unfold BivaluedDenseTable.flat
    have less : i.val*m+g.val < n*m := by
      have hi := Nat.mul_le_mul_right m i.isLt
      rw [Nat.succ_mul] at hi
      have hg := g.isLt
      omega
    have e : (⟨i.val*m+g.val, less⟩ : Fin (n*m)) = finProdFinEquiv (i,g) := by
      apply Fin.ext
      change i.val*m+g.val=g.val+m*i.val
      ring
    rw [e,Equiv.symm_apply_apply]
private theorem code_packet {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    BivaluedFramedInput.packet n m (valueScalars v) =
      BivaluedBitQuery.inputCode (BivaluedBitGraphCorrect.packet v) := by
  have eq (i : Fin (n*m)) : (valueScalars v)[i.val]?.getD 0 = BivaluedDenseTable.flat v i := by
    rw [valueScalars_eq]
    simp
  have aux (k : ℕ) : quoteBits (List.replicate k true) = List.replicate (2*k) true ++ [false] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,quoteBits_cons,ih,show 2*(k+1)=2*k+1+1 by omega]
      rfl
  have framed (k : ℕ) : quoteBits (List.replicate k true) = BivaluedFramedInput.dimensionWord k := by
    rw [aux,BivaluedFramedInput.dimensionWord,two_mul,List.replicate_add]
  simp only [BivaluedFramedInput.packet,BivaluedComparisonWordRAM.flagWord,
    BivaluedBitQuery.inputCode,BivaluedBitGraphCorrect.packet,prodCode,pairBits,unaryCode,id_eq,
    framed,eq,List.append_assoc]

private theorem eval_le (P : Polynomial ℕ) {s t : ℕ} (h : s ≤ t) : P.eval s ≤ P.eval t := by
  rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

noncomputable def sourceBudget : Polynomial ℕ := C 2 * X + C 2 + X^8 * (C 2 * X + C 5)
noncomputable def bitFuel : Polynomial ℕ := C 3 * BivaluedBitAllocation.program.bound.comp sourceBudget +
  C 2 * sourceBudget + C 2
noncomputable def ownerLength : Polynomial ℕ := C 4 * X^2 + C 1
noncomputable def beforeCost : Polynomial ℕ := C 110000 * (X+C 3)^10 +
  ((C 12 * X^2 + C 75) + (C (controller.stackCount+3) + ((C 18 * sourceBudget + C 10) +
    ((C (2*controller.states+64+1) * bitFuel + C 2) + (C 13 * ownerLength + C 7)))))

private theorem packet_length {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    (BivaluedBitQuery.inputCode (BivaluedBitGraphCorrect.packet v)).length ≤ sourceBudget.eval (n+m) := by
  simp only [BivaluedBitQuery.inputCode,BivaluedBitGraphCorrect.packet,prodCode,pairBits_length,
    unaryCode,List.length_replicate,id_eq,BivaluedDenseTable.code_size,sourceBudget,eval_add,eval_mul,
    eval_C,eval_X,eval_pow]
  have h : n*m ≤ (n+m)^2 := by nlinarith
  have p := Nat.pow_le_pow_left h 4
  have d : (n*m)^4 ≤ (n+m)^8 := by simpa only [← pow_mul] using p
  have e : (n*m)^4 * (2*(n+m+2)+1) ≤ (n+m)^8 * (2*(n+m)+5) :=
    Nat.mul_le_mul d (by omega)
  omega

private theorem owner_length {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    (listCode boolCode (BivaluedBitAllocation.bits (BivaluedBitGraphCorrect.packet v))).length ≤
      ownerLength.eval (n+m) := by
  rw [BivaluedBitAllocation.bits_length]
  simp only [BivaluedBitGraphCorrect.packet,ownerLength,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  nlinarith

theorem before (n m : ℕ) (v : Fin n → Fin m → ℚ) :
    let xs := valueScalars v
    let b := BivaluedComparisonWordRAM.base n m
    let answer := listCode boolCode (BivaluedBitAllocation.bits (BivaluedBitGraphCorrect.packet v))
    ∃ t, beforeOwners.Run (fun q => ratBits q ≤ BivaluedComparisonWordRAM.bits n m xs)
       (start [n,m] xs).memory (beforeCost.eval (n+m)) t ∧
      t.index 52=n ∧ t.index 54=m ∧ t.index sendBaseReg=b ∧ ScalarPacket t b answer := by
  let xs := valueScalars v
  let b := BivaluedComparisonWordRAM.base n m
  let B := BivaluedComparisonWordRAM.bits n m xs
  let P (q : ℚ) := ratBits q ≤ B
  let packet := BivaluedBitGraphCorrect.packet v
  let src := BivaluedBitQuery.inputCode packet
  let answer := listCode boolCode (BivaluedBitAllocation.bits packet)
  have len : xs.length=n*m := by simp [xs,valueScalars_eq]
  obtain ⟨pre,k,hk,preRun,idxN,idxM,idxB,idxPacket,cells⟩ := BivaluedFramedInput.public_input n m xs len
  have hb : 3 ≤ b := by dsimp [b,BivaluedComparisonWordRAM.base]; omega
  have word : BivaluedFramedInput.packet n m xs=src := code_packet v
  rw [word] at idxPacket cells
  obtain ⟨ports,portRun,hdata,nKeep,mKeep,srcLen,persist⟩ := BivaluedNativePorts.execution pre P
    preRun.safe_end b n m src.length hb idxB idxPacket idxN idxM
  have zero : P 0 := by
    have h : ratBits (0:ℚ)=3 := by decide
    unfold P B BivaluedComparisonWordRAM.bits
    omega
  have one : P 1 := by
    have h : ratBits (1:ℚ)=3 := by decide
    unfold P B BivaluedComparisonWordRAM.bits
    omega
  have packetIn : ScalarPacket ports (BivaluedNativePorts.layout b hb).recv src := by
    intro i hi
    change ports.data (b+i) = bitScalar src[i]
    rw [hdata]
    exact cells i hi
  let K := 3*BivaluedBitAllocation.program.bound.eval src.length+2*src.length+2
  have source : controller.ComputesWithin BivaluedNativeController.emptyOracle src K
      (fun _ out => out=answer) := by
    rw [controller]
    obtain ⟨k,c,run,ht,halt,_,out⟩ := BivaluedBitAllocation.deployed BivaluedNativeController.emptyOracle packet
    exact ⟨k,c,run,ht,halt,out⟩
  obtain ⟨out,hout,keep,_,result⟩ := BivaluedNativeController.execution controller src P
    (BivaluedNativePorts.layout b hb) ports ports persist portRun.safe_end zero one srcLen packetIn K
      (ownerLength.eval (n+m)) answer source (owner_length v)
  refine ⟨out,?_,(keep.2.2.1 52 (Or.inl rfl)).trans nKeep,
    (keep.2.2.1 54 (Or.inr rfl)).trans mKeep,keep.1,result⟩
  have inputLen : src.length ≤ sourceBudget.eval (n+m) := packet_length v
  have cost : K ≤ bitFuel.eval (n+m) := by
    simp only [K,bitFuel,eval_add,eval_mul,eval_C,eval_comp]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left 3 (eval_le BivaluedBitAllocation.program.bound inputLen))
      (Nat.mul_le_mul_left 2 inputLen)) 2
  have hnm : n*m ≤ (n+m)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_add_right n m) (Nat.le_add_left m n)
  have baseCost : 4*b+7 ≤ 12*(n+m)^2+75 := by
    calc
      4*b+7 = 12*(n*m)+75 := by dsimp [b,BivaluedComparisonWordRAM.base]; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 12 hnm) 75
  apply ((Fragment.Run.ofBlock preRun).seq ((Fragment.Run.ofBlock portRun).seq hout)).mono
  simp only [beforeCost,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  exact Nat.add_le_add hk (Nat.add_le_add baseCost (Nat.add_le_add_left
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 18 inputLen) 10)
      (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left (2*controller.states+64+1) cost) 2) _)) _))

noncomputable def finish : Fragment := .seq (.ofBlock (BivaluedOwnerBuffer.block sendBaseReg))
  (EF1FPO.V5OwnerOutputRAM.fragment BivaluedOwnerBuffer.layout 1)

noncomputable def finishCost : Polynomial ℕ := C 7 + X * (C 9 * X + C 8) + C 7 * (X+C 1)

theorem after {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ) (s : Memory ℚ)
    (safe : BivaluedCostQueryRAM.safe (BivaluedComparisonWordRAM.bits n m (valueScalars v)) s)
    (nd : s.index 52=n) (md : s.index 54=m)
    (base : s.index sendBaseReg=BivaluedComparisonWordRAM.base n m)
    (packet : ScalarPacket s (BivaluedComparisonWordRAM.base n m)
      (listCode boolCode (BivaluedBitAllocation.bits (BivaluedBitGraphCorrect.packet v)))) :
    ∃ t, finish.Run (fun q => ratBits q ≤ BivaluedComparisonWordRAM.bits n m (valueScalars v))
      s (finishCost.eval (n+m)) t ∧ ∀ g, t.data g.val=((BivaluedSolver.solve hn v g).val:ℚ) := by
  let b := BivaluedComparisonWordRAM.base n m
  let B := BivaluedComparisonWordRAM.bits n m (valueScalars v)
  let p := BivaluedBitGraphCorrect.packet v
  let xs := listCode boolCode (BivaluedBitAllocation.bits p)
  let A := BivaluedSolver.solve hn v
  have len : xs.length = 4*(m*n)+1 := BivaluedBitAllocation.bits_length p
  have cell (g : Fin m) (i : Fin n) :
      s.data (b+4*(g.val*n+i.val)+2) = if i.val < (A g).val then 1 else 0 := by
    let j := 4*(g.val*n+i.val)+2
    have h := Nat.mul_le_mul_right n g.isLt
    rw [Nat.succ_mul] at h
    have ilt := i.isLt
    have room : j < xs.length := by rw [len]; dsimp [j]; omega
    have want : xs[j]=decide (i.val < (A g).val) := by
      have read := BivaluedBitAllocation.cell_correct hn v g i
      change xs.getD j false = _ at read
      rwa [List.getD_eq_getElem _ _ room] at read
    have seen := packet j room
    change s.data (b+j)=bitScalar xs[j] at seen
    simpa [bitScalar,want,j,Nat.add_assoc] using seen
  have hb : 2 ≤ b := by dsimp [b,BivaluedComparisonWordRAM.base]; omega
  have small (k : ℕ) (h : k ≤ n) : ratBits (k:ℚ) ≤ B := by
    have height : Height k (k:ℚ) := by
      constructor
      · simpa using (Nat.lt_two_pow_self.le : k ≤ 2^k)
      · simpa using (Nat.one_le_pow k 2 (by decide : 0 < (2:ℕ)))
    exact height.ratBits.trans (by dsimp [B,BivaluedComparisonWordRAM.bits]; omega)
  obtain ⟨u,dec,loc,dim,buffered⟩ := BivaluedOwnerBuffer.execution s safe hn hb base nd md small A cell
  have sep : m ≤ u.index BivaluedOwnerBuffer.layout.base := by
    rw [loc]
    have h := Nat.le_mul_of_pos_left m hn
    dsimp [b,BivaluedComparisonWordRAM.base]
    omega
  obtain ⟨t,copy,owners,_,_⟩ := EF1FPO.V5OwnerOutputRAM.run_owners BivaluedOwnerBuffer.layout
    1 u (fun q => ratBits q ≤ B) dec.safe_end dim sep A buffered
  refine ⟨t, ((Fragment.Run.ofBlock dec).seq copy).mono ?_,owners⟩
  simp only [finishCost,eval_add,eval_mul,eval_C,eval_X,RAM.polyBound,pow_one]
  have h := Nat.mul_le_mul (Nat.le_add_left m n) (show 9*n+8 ≤ 9*(n+m)+8 by omega)
  omega

private noncomputable def registers : Polynomial ℕ := C 211 + C 64 * X

private theorem trace {n m T : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (hv : PersonalizedBivalued v) (f : Fragment) (t : Memory ℚ)
    (run : f.Run (fun q => ratBits q ≤ BivaluedComparisonWordRAM.bits n m (valueScalars v))
      (start [n,m] (valueScalars v)).memory T t)
    (owners : ∀ g, t.data g.val=((BivaluedSolver.solve hn v g).val:ℚ)) :
    ∃ (k : ℕ) (states : Fin (k+1) → State ℚ) (A : Allocation n m),
      Trace (Fragment.decisionProgram f (.addrLT 0 0) 0 0) (start [n,m] (valueScalars v)) k states ∧
      k ≤ T+2 ∧
      (∀ time, scalarBound (registers.eval (n+m+totalBits (valueScalars v)+1)) (states time)) ∧
      (states (Fin.last k)).output.isSome = true ∧
      (∀ g, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
      IntegralSolution ((m/n : ℕ) : ℤ) (upperSize n m : ℤ) (toReal v) A := by
  obtain ⟨k,hk,states,path,halt,out,size⟩ := Fragment.run_decision run (.addrLT 0 0) 0 0
  refine ⟨k,states,BivaluedSolver.solve hn v,path,hk,?_,by simp [halt],?_,
    BivaluedSolver.solve_spec hn v hv⟩
  · have eq : registers.eval (n+m+totalBits (valueScalars v)+1) =
        BivaluedComparisonWordRAM.bits n m (valueScalars v) := by
      simp only [registers,eval_add,eval_mul,eval_C,eval_X,BivaluedComparisonWordRAM.bits]
      omega
    rw [eq]
    exact size
  · intro g
    have eq := congrArg (fun s : Memory ℚ => s.data g.val) out
    exact eq.trans (owners g)

end BivaluedExecution

/-- A4. One rational RAM, polynomially many arithmetic instructions in
dimensions alone, and polynomial bit length at each step. Its output registers
give one owner per item. The two mass bounds are derived from the dimensions. -/
private theorem bivalued_dimension_scalar :
    ∃ (program : RAM.Program) (operations bits : Polynomial ℕ),
      ∀ {n m : ℕ}, 0 < n → ∀ v : Fin n → Fin m → ℚ, PersonalizedBivalued v →
        ∃ (k : ℕ) (states : Fin (k+1) → RAM.State ℚ) (A : Allocation n m),
          RAM.Trace program (RAM.start [n,m] (valueScalars v)) k states ∧
          k ≤ operations.eval (n+m) ∧
          (∀ t, RAM.scalarBound (bits.eval (n+m+RAM.totalBits (valueScalars v)+1)) (states t)) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          IntegralSolution ((m/n : ℕ) : ℤ) (upperSize n m : ℤ) (toReal v) A := by
  let f := RAM.Callable.Fragment.seq BivaluedExecution.beforeOwners BivaluedExecution.finish
  let steps := BivaluedExecution.beforeCost + BivaluedExecution.finishCost + Polynomial.C 2
  refine ⟨RAM.Callable.Fragment.decisionProgram f (.addrLT 0 0) 0 0,steps,
    BivaluedExecution.registers,?_⟩
  intro n m hn v hv
  obtain ⟨mid,first,nd,md,base,packet⟩ := BivaluedExecution.before n m v
  obtain ⟨last,final,owners⟩ := BivaluedExecution.after hn v mid first.safe_end nd md base packet
  have execution : f.Run (fun q => RAM.ratBits q ≤ BivaluedComparisonWordRAM.bits n m (valueScalars v))
      (RAM.start [n,m] (valueScalars v)).memory
      (BivaluedExecution.beforeCost.eval (n+m)+BivaluedExecution.finishCost.eval (n+m)) last :=
    RAM.Callable.Fragment.Run.seq first final
  obtain ⟨k,states,A,run,clock,bounds,halt,output,correct⟩ :=
    BivaluedExecution.trace hn v hv f last execution owners
  exact ⟨k,states,A,run,by simpa only [steps,Polynomial.eval_add,Polynomial.eval_C] using clock,
    bounds,halt,output,correct⟩

/-- Binary lengths of the two dimensions and the dense signed rational table. -/
def bivaluedInputBits (n m : ℕ) (xs : List ℚ) : ℕ := n.log2+1+(m.log2+1)+RAM.totalBits xs

private theorem input_controls_dimensions {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) : n+m ≤ 2*RAM.totalBits (valueScalars v) := by
  have listBits (xs : List ℚ) : xs.length ≤ RAM.totalBits xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have positive : 1 ≤ RAM.ratBits a := by unfold RAM.ratBits; omega
      simp only [List.length_cons,RAM.totalBits,List.map_cons,List.sum_cons] at *
      omega
  have len : (valueScalars v).length=n*m := by rw [BivaluedExecution.valueScalars_eq,List.length_ofFn]
  have h := listBits (valueScalars v)
  have h₁ := Nat.le_mul_of_pos_right n hm
  have h₂ := Nat.le_mul_of_pos_left m hn
  omega

private theorem guarded_scalar_width {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ) :
    (if m=0 then 3 else BivaluedComparisonWordRAM.bits n m (valueScalars v)) ≤
      BivaluedExecution.registers.eval (3*bivaluedInputBits n m (valueScalars v)) := by
  simp only [BivaluedExecution.registers,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,BivaluedComparisonWordRAM.bits,bivaluedInputBits]
  split
  · omega
  · rename_i hm
    have h := input_controls_dimensions hn (Nat.pos_of_ne_zero hm) v
    omega

private theorem index_width_of_bound {a j : ℕ} (b : ℕ) (h : j ≤ a+b) :
    j.log2+1 ≤ a.log2+b+2 := by
  by_cases hj : j=0
  · simp [hj]
  have ha : a < 2^(a.log2+b+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b ≤ 2^(a.log2+b+1) :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) (by omega))
  have hjpow : j < 2^(a.log2+b+2) := by
    rw [pow_succ]
    omega
  exact (Nat.log2_lt hj).2 hjpow

private theorem start_index_le (n m : ℕ) (xs : List ℚ) (j : ℕ) :
    (RAM.start [n,m] xs).index j ≤ n+m := by
  cases j with
  | zero => change n ≤ n+m; omega
  | succ j =>
    cases j with
    | zero => change m ≤ n+m; omega
    | succ j => change 0 ≤ n+m; omega

private theorem guarded_address_width {p : RAM.Program} {n m k B : ℕ} {xs : List ℚ}
    {states : Fin (k+1) → RAM.State ℚ} (trace : RAM.Trace p (RAM.start [n,m] xs) k states)
    (clock : Polynomial ℕ) (time : k ≤ clock.eval (n+m)) (empty : m=0 → k ≤ 3)
    (dimension : m≠0 → n+m ≤ 2*B) (header : n.log2 ≤ B)
    (t : Fin (k+1)) (j : ℕ) :
    ((states t).index j).log2+1 ≤ RAM.addressBudget p+8+2*B+clock.eval (2*B) := by
  let D := RAM.addressBudget p
  have init (j : ℕ) : (RAM.start [n,m] xs).index j ≤ D+(n+m) :=
    (start_index_le n m xs j).trans (Nat.le_add_left _ _)
  have a : (states t).index j ≤ D+(n+m)+t.val :=
    RAM.Callable.trace_indexBound (b:=D+(n+m)) (Nat.le_add_right D _) init trace t j
  by_cases hm : m=0
  · have w := index_width_of_bound (a:=n) (j:=(states t).index j) (D+3) (by
      have ht : t.val ≤ k := Nat.le_of_lt_succ t.isLt
      have hk := empty hm
      omega)
    omega
  · have ht : t.val ≤ k := Nat.le_of_lt_succ t.isLt
    have size := dimension hm
    have tk := time.trans (BivaluedExecution.eval_le clock size)
    have jsize := Nat.log2_le_self ((states t).index j)
    omega

/-- A4. One signed rational RAM and polynomially many steps in the dimensions.
Both the scalar and address registers have polynomial binary widths in the original input. -/
theorem bivalued_strongly_polynomial :
    ∃ (program : RAM.Program) (operations bits : Polynomial ℕ),
      ∀ {n m : ℕ}, 0 < n → ∀ v : Fin n → Fin m → ℚ, PersonalizedBivalued v →
        ∃ (k : ℕ) (states : Fin (k+1) → RAM.State ℚ) (A : Allocation n m),
          RAM.Trace program (RAM.start [n,m] (valueScalars v)) k states ∧
          k ≤ operations.eval (n+m) ∧
          (∀ t, RAM.scalarBound (bits.eval (bivaluedInputBits n m (valueScalars v))) (states t)) ∧
          (∀ t j, ((states t).index j).log2+1 ≤ bits.eval (bivaluedInputBits n m (valueScalars v))) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          IntegralSolution ((m/n : ℕ) : ℤ) (upperSize n m : ℤ) (toReal v) A := by
  let inner := RAM.Callable.Fragment.seq BivaluedExecution.beforeOwners BivaluedExecution.finish
  let zero := RAM.Callable.Fragment.ofBlock RAM.Block.skip
  let test : RAM.Cond := .addrLT 2 1
  let guarded := RAM.Callable.Fragment.branch test inner zero
  let program := guarded.program 0
  let operations := BivaluedExecution.beforeCost + BivaluedExecution.finishCost + Polynomial.C 3
  let bits := Polynomial.C (RAM.addressBudget program+8) + Polynomial.C 2 * Polynomial.X +
    operations.comp (Polynomial.C 2 * Polynomial.X) +
      BivaluedExecution.registers.comp (Polynomial.C 3 * Polynomial.X)
  refine ⟨program,operations,bits,?_⟩
  intro n m hn v hv
  let xs := valueScalars v
  let memory := (RAM.start [n,m] xs).memory
  let scalarWidth := if m=0 then 3 else BivaluedComparisonWordRAM.bits n m xs
  let A := BivaluedSolver.solve hn v
  let T := BivaluedExecution.beforeCost.eval (n+m)+BivaluedExecution.finishCost.eval (n+m)
  have guard : test.test memory=decide (0 < m) := rfl
  have execution : ∃ t q, q+1 ≤ operations.eval (n+m) ∧ (m=0 → q ≤ 1) ∧
      guarded.Run (fun x => RAM.ratBits x ≤ scalarWidth) memory q t ∧
      ∀ g, t.data g.val=((A g).val:ℚ) := by
    by_cases empty : m=0
    · have words : xs=[] := by
        apply List.eq_nil_of_length_eq_zero
        rw [show xs = List.ofFn (BivaluedDenseTable.flat v) from BivaluedExecution.valueScalars_eq v,
          List.length_ofFn,empty,Nat.mul_zero]
      have safe : ∀ j, RAM.ratBits (memory.data j) ≤ scalarWidth := by
        intro j
        change RAM.ratBits (xs[j]?.getD 0) ≤ _
        have zero : RAM.ratBits (0:ℚ)=3 := by decide
        simp [words,scalarWidth,empty,zero]
      have run : zero.Run (fun q => RAM.ratBits q ≤ scalarWidth) memory 0 memory :=
        RAM.Callable.Fragment.Run.ofBlock (.skip safe)
      refine ⟨memory,1,?_,fun _ => le_rfl,?_,?_⟩
      · simp only [operations,Polynomial.eval_add,Polynomial.eval_C]; omega
      · exact RAM.Callable.Fragment.Run.branchFalse (by simp [guard,empty]) inner run
      · intro g; have h := g.isLt; omega
    · obtain ⟨mid,first,nd,md,base,packet⟩ := BivaluedExecution.before n m v
      obtain ⟨last,final,owners⟩ := BivaluedExecution.after hn v mid first.safe_end nd md base packet
      have run : inner.Run (fun q => RAM.ratBits q ≤ scalarWidth) memory T last := by
        rw [show scalarWidth=BivaluedComparisonWordRAM.bits n m xs from if_neg empty]
        exact RAM.Callable.Fragment.Run.seq first final
      refine ⟨last,1+T+1,?_,fun h => (empty h).elim,?_,owners⟩
      · simp only [operations,T,Polynomial.eval_add,Polynomial.eval_C]; omega
      · exact RAM.Callable.Fragment.Run.branchTrue (by simp [guard,Nat.pos_of_ne_zero empty]) run zero
  obtain ⟨out,q,upper,noItems,run,owners⟩ := execution
  obtain ⟨k,hk,states,path,halt,final,scalars⟩ := RAM.Callable.Fragment.run_halt run 0
  let length := bivaluedInputBits n m xs
  have hs : scalarWidth ≤ BivaluedExecution.registers.eval (3*length) := guarded_scalar_width hn v
  have hclock := hk.trans upper
  have sizes : bits.eval length = RAM.addressBudget program+8+2*length+operations.eval (2*length)+
      BivaluedExecution.registers.eval (3*length) := by
    simp only [bits,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_comp]
  have dim (h : m≠0) : n+m ≤ 2*length := by
    have covered : RAM.totalBits (valueScalars v) ≤ length := by
      dsimp [length,xs,bivaluedInputBits]
      omega
    exact (input_controls_dimensions hn (Nat.pos_of_ne_zero h) v).trans
      (Nat.mul_le_mul_left 2 covered)
  have header : n.log2 ≤ length := by dsimp [length,bivaluedInputBits]; omega
  refine ⟨k,states,A,path,hclock,?_,?_,by simp [halt],?_,BivaluedSolver.solve_spec hn v hv⟩
  · intro t j
    rw [sizes]
    exact (scalars t j).trans (hs.trans (Nat.le_add_left ..))
  · intro t j
    rw [sizes]
    exact (guarded_address_width path operations hclock (fun h => by have := noItems h; omega)
      dim header t j).trans (Nat.le_add_right ..)
  · intro g
    exact (congrArg (fun s : RAM.Memory ℚ => s.data g.val) final).trans (owners g)

end FairDivision.FE.MixedManna.Interval
