import EF1FPO.StronglyPolynomial.EllipsoidNativeSearch
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.FrameHeaders
import OAI.Optimization.LinearProgramming.RAM.RAMFrame
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! Address setup and exact iteration quota for the native search. The setup
computes the natural threshold as a rational integer and counts doublings.
The short-trial routine supplies the tape layouts and arithmetic. -/

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.RAM.Tape
open OAI.Optimization.LinearProgramming.RAM.Call (HeaderPlan)
open EF1FPO.V5RamSize
namespace EF1FPO.V5NativeSearchSetup

abbrev Mem := Memory ℚ
abbrev Layout := V5EllipsoidMatrix.Layout
abbrev Safe := V5EllipsoidNativeSearch.Safe
abbrev Term := AddressTerm 112
abbrev Plan := HeaderPlan 112
private def reg (i : Fin 112) : Term := .reg i

def matrixOrigin : ℕ := 1024

def layout (D : ℕ) : Layout :=
  let A := matrixOrigin
  let a := A+D*D
  let u := a+D
  let c := u+D
  let C := c+D
  ⟨A,a,u,c,C,C+D⟩

def expCap (D M : ℕ) : ℕ := V5EllipsoidSqrtBounds.budgetExponent D (M+1)
def quotaWidth (D M : ℕ) : ℕ := 3+2*expCap D M
def base (D M n k : ℕ) : ℕ := (layout D).S+D*D+V5EllipsoidSqrtBounds.rootExponent D M+
  V5EllipsoidSqrtBounds.gridExponent D k+V5EllipsoidStepRAM.bracketExp D M+
    V5EllipsoidStepRAM.accuracyExp D+D+M+n+k+512
def cap (D M n k : ℕ) : ℕ := base D M n k+V5EllipsoidStepRAM.step.localBudget+V5EllipsoidNativeSearch.stepCap D M

def primitive (F D : ℕ) := F+D
def dir (F D n : ℕ) (side : Bool) := F+2*D+(if side then n else 0)
def hdr (F D n : ℕ) (side : Bool) (i : ℕ) := F+2*D+2*n+(if side then 2*n else 0)+2*i
def head (F D n : ℕ) (side : Bool) (i : ℕ) := F+2*D+6*n+(if side then n*(n+1) else 0)+(n+1)*i
def endAddr (F D n : ℕ) := F+2*D+6*n+2*n*(n+1)
def factor (F i : ℕ) := F+i
def outputBase (F D : ℕ) := F+D

def Inputs (D M n k F p : ℕ) (m : Mem) : Prop :=
  m.index 232=D ∧ m.index 233=M ∧ m.index 234=n ∧ m.index 235=k ∧
    m.index 236=F ∧ m.index 237=p

structure ScheduleAt (D M n k : ℕ) (m : Mem) : Prop where
  step : V5EllipsoidStepRAM.Addresses D M k (layout D) m
  quota : m.index 85=V5SignSearch.queryBudget D M
  agents : m.index 76=n
  baseReg : m.index 69=base D M n k
  capReg : m.index 71=cap D M n k
  stepClock : m.index 68=V5EllipsoidNativeSearch.stepCap D M
  stepWidth : m.index 67=V5EllipsoidNativeSearch.widthCap D M
  limitReg : m.index 52=V5EllipsoidNativeSearch.limit D M
  low : ∀ i ≤ 44, m.index i ≤ base D M n k

structure Descriptors (D n F p : ℕ) (m : Mem) : Prop where
  precision : m.index 80=p
  costs : m.index 82=F+D+n
  result : m.index 140=outputBase F D
  primitiveBase : m.index 141=primitive F D
  leftBase : m.index 142=dir F D n false
  rightBase : m.index 143=dir F D n true
  leftHeader : m.index 144=hdr F D n false 0
  rightHeader : m.index 145=hdr F D n true 0
  leftHead : m.index 146=head F D n false 0
  rightHead : m.index 147=head F D n true 0
  primitiveEnd : m.index 221=F+2*D
  leftEnd : m.index 222=dir F D n false+n
  rightEnd : m.index 227=dir F D n true+n
  names : ∀ i < D, m.index (primitive F D+i)=factor F i
  signedHop : ∀ i < D, m.index (factor F i)=(layout D).a+i
  centerHop : ∀ i < D, m.index ((layout D).a+i)=(layout D).c+i
  directory : ∀ side i, i < n → m.index (dir F D n side+i)=hdr F D n side i
  heads : ∀ side i, i < n → m.index (hdr F D n side i)=head F D n side i
  empty : ∀ side i, i < n → m.index (hdr F D n side i+1)=0

def indexWritten (D n F i : ℕ) : Prop :=
  i < 232 ∨ ((layout D).a ≤ i ∧ i<(layout D).a+D) ∨ (F ≤ i ∧ i < endAddr F D n)

def initialOps : List Boot.AddressOp := (List.range 112).map (fun i => .set i 0) ++
  [.copy 0 232,.copy 1 233,.copy 76 234,.copy 2 235]

def prePlan : Plan := [
  (42,reg 0*reg 0),(3,.val matrixOrigin),(4,reg 3+reg 42),(5,reg 4+reg 0),
  (6,reg 5+reg 0),(7,reg 6+reg 0),(8,reg 7+reg 0),
  (44,2*reg 0+4),(41,2*reg 2+3*reg 0+9),
  (50,3*reg 0+1),(51,5+reg 0+reg 50*reg 50+reg 50*(reg 50+2*(reg 1+1)+1)+(reg 1+1)),
  (52,4*(reg 0+1)*(reg 51*reg 0+1)),(53,2*reg 52+3*reg 0+9),(54,60+6*reg 52+14*reg 0),
  (55,reg 0*(reg 0*(reg 54+reg 1+1)+reg 1+1)),(40,reg 55+2*reg 53+1),
  (56,reg 50*(reg 1*reg 1)+1),(57,8*reg 0*reg 1),
  (60,3+2*(reg 54+reg 1)),(61,3+2*(reg 55+2*reg 53)),(62,3+2*(2*reg 40+1)),(63,3+2*(reg 40+reg 53))]

def maxStep (d a b : ℕ) : Block := .branch (.addrLT a b) (.op (.addrCopy d b)) (.op (.addrCopy d a))
def maxima : Block := .seq (maxStep 64 62 63) (.seq (maxStep 64 61 64) (maxStep 64 60 64))

def postPlan : Plan := [
  (65,64*(reg 64+reg 44+reg 0+reg 53+1)),(66,2*(reg 0*(2*reg 65+1))+3*reg 65+1),
  (43,reg 66+reg 53+1),(67,10*(reg 66+reg 43+reg 53+1)),
  (68,8+(4*reg 53+4)+(reg 0*(9*reg 0+12)+4)+(9*reg 0+8)+(14*reg 40+13)+(4*reg 0+4)+
    (4*reg 43+4*reg 44+7)+13+(reg 0*(7*(reg 43+1)+19)+5)+
    (reg 0*(reg 0*(7*(reg 43+1)+28)+7)+5)+(9*reg 42+4)+(9*reg 0+4)),
  (69,reg 8+reg 42+reg 40+reg 41+reg 43+reg 44+reg 0+reg 1+reg 76+reg 2+512),
  (71,reg 69+.val V5EllipsoidStepRAM.step.localBudget+reg 68),
  (85,4*(reg 0+1)*(reg 98*reg 0+1)),
  (73,2*reg 0),(74,reg 73+reg 76),(75,reg 74+reg 76),
  (77,reg 75+2*reg 76),(79,reg 77+2*reg 76),(81,reg 79+reg 76*(reg 76+1)),
  (83,reg 0+reg 76),(84,reg 76+1)]

def castIndex (dst size : ℕ) : Block := .seq (.op (.const dst 0))
  (.forRange 172 size (.op (.add dst dst 104)))
def witnessLoop : Block := .forRange 172 50 (Block.straight
  [.add 103 103 104,.mul 105 105 103,.mul 105 105 102])
def testQuota : Block := .loop (.scalarLT 107 106) (Block.straight [.add 107 107 107,.incr 98 98])
def quotaBlock : Block := .seq (.op (.const 104 1)) (.seq (castIndex 102 56) (.seq (castIndex 109 57)
  (.seq (Block.straight [.const 103 0,.const 105 1]) (.seq witnessLoop
  (.seq (Block.straight [.add 106 105 104,.mul 106 106 109,.const 107 1,.addrConst 98 0])
    (.seq testQuota (Block.straight ((List.range 8).map (fun i => .const (102+i) 0)))))))))

def relative (dst size : ℕ) : Block := .seq (.op (.addrCopy dst 236))
  (.forRange 173 size (.op (.incr dst dst)))
noncomputable def polynomialQuota : Polynomial ℕ := Polynomial.C 131072 * (Polynomial.X+1)^5
def moves : List (ℕ × ℕ) :=
  [(140,0),(141,0),(142,73),(143,74),(144,75),(145,77),(146,79),(147,81),
   (82,83),(221,73),(222,74),(227,75)]
def relocate : List (ℕ × ℕ) → Block
  | [] => .skip
  | (dst,size)::xs => .seq (relative dst size) (relocate xs)
def relocateCost (a : List (ℕ × ℕ)) (m : Mem) := (a.map fun p => 4*m.index p.2+3).sum

def primOps : List Boot.AddressOp := [
  .store 157 156,.store 156 158,.store 158 159,
  .incr 156 156,.incr 157 157,.incr 158 158,.incr 159 159]
def primitiveBlock : Block := .seq (Boot.program [.copy 156 236,.copy 157 141,.copy 158 4,.copy 159 6])
  (.forRange 160 0 (Boot.program primOps))
def pathOps : List Boot.AddressOp := [.store 175 176,.store 176 177,.incr 176 176,
  .store 176 171,.incr 176 176,.incr 175 175]
def pathBlock (d h p : ℕ) : Block := .seq (Boot.program [.copy 175 d,.copy 176 h,.copy 177 p,.set 171 0])
  (.forRange 178 76 (.seq (Boot.program pathOps) (seekBlock 177 177 174 84)))
def pathCost (n : ℕ) := 6+n*(12+4*(n+1))
def descriptorBlock : Block := .seq (relocate moves) (.seq primitiveBlock
  (.seq (pathBlock 142 144 146) (.seq (pathBlock 143 145 147)
    (.seq (.op (.addrCopy 80 237)) (.straight [.const 138 0,.const 139 0])))))

noncomputable def endBudget : Plan → Polynomial ℕ
  | [] => Polynomial.X
  | (_,e)::xs => (endBudget xs).comp (Polynomial.X+e.boundValue)

noncomputable def planEnd : Polynomial ℕ :=
  (endBudget prePlan).comp (Polynomial.X+1)+polynomialQuota
noncomputable def timePolynomial : Polynomial ℕ := Polynomial.C 4096+
  (HeaderPlan.budget prePlan).comp (Polynomial.X+1)+polynomialQuota+
  (HeaderPlan.budget postPlan).comp planEnd+Polynomial.C 4096*(Polynomial.X+1)^3

def scheduleBlock : Block := .seq (Boot.program initialOps)
  (.seq (HeaderPlan.code 192 prePlan) (.seq quotaBlock (.seq maxima (HeaderPlan.code 192 postPlan))))
def fragment : Fragment := Fragment.ofBlock (.seq scheduleBlock descriptorBlock)

instance : fragment.FixedAccess := by unfold fragment; infer_instance

def scalarWritten (i : ℕ) : Prop := (102 ≤ i ∧ i ≤ 109) ∨ i=138 ∨ i=139

open Block.Eval

private theorem put_safe {m : Mem} {W : ℕ} {q : ℚ} (h : Safe W m) (i : ℕ)
    (hq : ratBits q ≤ W) : Safe W (m.putData i q) :=
  Memory.AllData.putData (m:=m) (P:=fun r : ℚ => ratBits r ≤ W) h i hq

private theorem shortNat {n E W : ℕ} (hn : n ≤ 2^E) (hw : 3+2*E ≤ W) :
    ratBits (n : ℚ) ≤ W := by
  have ht : Height E (n : ℚ) := ⟨by simpa using hn, by simp [Nat.one_le_pow]⟩
  exact ht.ratBits.trans hw

private theorem zeroSafe {W : ℕ} (h : 3 ≤ W) : ratBits (0 : ℚ) ≤ W :=
  (show ratBits (0 : ℚ)=3 by decide).le.trans h

private theorem cast_index_correct (dst size N E W : ℕ) (m : Mem) (hm : Safe W m)
    (hne : dst≠104) (hi : size≠172) (hn : m.index size=N) (one : m.data 104=1)
    (small : N ≤ 2^E) (wide : 3+2*E ≤ W) :
    ∃ t, Block.Eval (Safe W) (castIndex dst size) m (4*N+3) t ∧
      t.data dst=(N : ℚ) ∧ (∀ i, i≠dst → t.data i=m.data i) ∧
      ∀ i, i≠172 → t.index i=m.index i := by
  let s := m.putData dst 0
  have hs : Safe W s := put_safe hm _ (zeroSafe (by omega))
  let I (j : ℕ) (u : Mem) := Safe W u ∧ u.index 172=j ∧ u.data dst=(j : ℚ) ∧
    (∀ i, i≠dst → u.data i=m.data i) ∧ ∀ i, i≠172 → u.index i=m.index i
  have ini : I 0 (s.putIndex 172 0) := by
    exact ⟨hs, by simp, by simp [s], fun i h => by simp [s,h], fun i h => by simp [s,h]⟩
  obtain ⟨t,rt,_,_,tv,tf,ti⟩ := forRange_invariant_exact (body := .op (.add dst dst 104))
    172 size N 1 I s hs ini
    (fun _ _ u => ⟨u.1,u.2.1,(u.2.2.2.2 size hi).trans hn⟩) (by
      intro j hj u ⟨hu,uj,uv,ud,ui⟩
      let v := u.putData dst (u.data dst+u.data 104)
      have nv : u.data dst+u.data 104 = ((j+1 : ℕ) : ℚ) := by
        rw [uv,ud 104 hne.symm,one,Nat.cast_add,Nat.cast_one]
      have hv : Safe W v := put_safe hu _ (by
        rw [nv]
        exact shortNat ((show j+1 ≤ N by omega).trans small) wide)
      exact ⟨v,op_add u dst dst 104 hu hv,hv,by simp [v,uj],by simp [v,nv],
        fun i hi => by simp [v,hi,ud i hi],fun i hi => by simp [v,hi,ui i hi]⟩)
  refine ⟨t,?_,tv,tf,ti⟩
  unfold castIndex
  rw [show 4*N+3=1+(N*(1+3)+2) by omega]
  exact (op_const m dst 0 hm hs).seq rt

private def partialWitness (B j : ℕ) : ℕ := j.factorial * B^j

private theorem witness_mono {B i j : ℕ} (hB : 1 ≤ B) (h : i ≤ j) : partialWitness B i ≤ partialWitness B j :=
  Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right (by omega) h)

private theorem witness_succ (B j : ℕ) : partialWitness B j*(j+1)*B=partialWitness B (j+1) := by
  simp only [partialWitness,Nat.factorial_succ,pow_succ]
  ac_rfl

private theorem witness_correct (N B E W : ℕ) (m : Mem) (hm : Safe W m)
    (len : m.index 50=N) (raw : m.data 102=(B : ℚ)) (j0 : m.data 103=0)
    (unit : m.data 104=1) (v0 : m.data 105=1) (hp : 1 ≤ B)
    (hn : N ≤ 2^E) (hwit : partialWitness B N ≤ 2^E) (wide : 3+2*E ≤ W) :
    ∃ t, Block.Eval (Safe W) witnessLoop m (6*N+2) t ∧
      t.data 105=(partialWitness B N : ℚ) ∧
      (∀ i, i≠103 → i≠105 → t.data i=m.data i) ∧ ∀ i, i≠172 → t.index i=m.index i := by
  let I (j : ℕ) (s : Mem) := Safe W s ∧ s.index 172=j ∧ s.data 103=(j : ℚ) ∧
    s.data 105=(partialWitness B j : ℚ) ∧ (∀ i, i≠103 → i≠105 → s.data i=m.data i) ∧
    ∀ i, i≠172 → s.index i=m.index i
  have ini : I 0 (m.putIndex 172 0) :=
    ⟨hm,by simp,by simpa using j0,by simpa [partialWitness] using v0,fun _ _ _ => rfl,
      fun i hi => Memory.putIndex_ne _ hi _⟩
  obtain ⟨t,rt,_,_,_,val,df,ix⟩ := forRange_invariant_exact
    (body:=Block.straight [.add 103 103 104,.mul 105 105 103,.mul 105 105 102])
    172 50 N 3 I m hm ini
      (fun _ _ h => ⟨h.1,h.2.1,(h.2.2.2.2.2 50 (by decide)).trans len⟩) (by
        intro j hj u ⟨hu,uj,u103,u105,uf,ui⟩
        let s := u.putData 103 ((j+1 : ℕ) : ℚ)
        let z := s.putData 105 ((partialWitness B j*(j+1) : ℕ) : ℚ)
        let t := z.putData 105 ((partialWitness B (j+1) : ℕ) : ℚ)
        have h103 : u.data 103+u.data 104=((j+1 : ℕ) : ℚ) := by
          rw [u103,uf 104 (by decide) (by decide),unit,Nat.cast_add,Nat.cast_one]
        have hmul : partialWitness B j*(j+1) ≤ partialWitness B (j+1) := by
          rw [← witness_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hnext := (witness_mono hp (show j+1 ≤ N by omega)).trans hwit
        have hs : Safe W s := put_safe hu _ (shortNat ((show j+1 ≤ N by omega).trans hn) wide)
        have hz : Safe W z := put_safe hs _ (shortNat (hmul.trans hnext) wide)
        have ht : Safe W t := put_safe hz _ (shortNat hnext wide)
        have es : Block.Eval (Safe W) (.op (.add 103 103 104)) u 1 s := by
          simpa only [h103] using op_add u 103 103 104 hu (by simpa only [h103] using hs)
        have ez : Block.Eval (Safe W) (.op (.mul 105 105 103)) s 1 z := by
          have a : s.data 105*s.data 103=((partialWitness B j*(j+1) : ℕ) : ℚ) := by
            simp [s,u105,Nat.cast_mul]
          simpa only [a] using op_mul s 105 105 103 hs (by simpa only [a] using hz)
        have et : Block.Eval (Safe W) (.op (.mul 105 105 102)) z 1 t := by
          have a : z.data 105*z.data 102=((partialWitness B (j+1) : ℕ) : ℚ) := by
            rw [show z.data 102=(B : ℚ) by simp [z,s,uf 102 (by decide) (by decide),raw]]
            rw [show z.data 105=((partialWitness B j*(j+1) : ℕ) : ℚ) by simp [z],← Nat.cast_mul,witness_succ]
          simpa only [a] using op_mul z 105 105 102 hz (by simpa only [a] using ht)
        refine ⟨t,es.seq (ez.seq (et.seq (.skip ht))),ht,by simp [t,z,s,uj],by simp [t,z,s],by simp [t],?_,?_⟩
        · intro i h1 h2; simp [t,z,s,h1,h2,uf i h1 h2]
        · intro i hi; simp [t,z,s,hi,ui i hi])
  exact ⟨t,by simpa [witnessLoop,Nat.mul_comm] using rt,val,df,ix⟩

private def threshold (D M : ℕ) : ℕ := 2*V5SignSearch.ballScale D M*M

private theorem exp_le (D M : ℕ) : V5SignSearch.bitBudget D M ≤ expCap D M := by
  apply (V5SignSearch.bitBudget_le D M).trans
  unfold expCap V5SignSearch.budgetExponent V5EllipsoidSqrtBounds.budgetExponent
  dsimp only
  have h := Nat.log2_le_self M
  gcongr

private theorem threshold_le (D M : ℕ) : threshold D M ≤ 2^expCap D M :=
  (V5SignSearch.bitBudget_spec D M).trans (Nat.pow_le_pow_right (by decide) (exp_le D M))

private theorem test_quota_correct (D M W : ℕ) (m : Mem) (hm : Safe W m)
    (wide : quotaWidth D M ≤ W) (x : m.data 106=(threshold D M : ℚ))
    (power : m.data 107=1) (zero : m.index 98=0) :
    ∃ t, Block.Eval (Safe W) testQuota m (4*V5SignSearch.bitBudget D M+1) t ∧
      t.index 98=V5SignSearch.bitBudget D M ∧
      (∀ i, i≠107 → t.data i=m.data i) ∧ ∀ i, i≠98 → t.index i=m.index i := by
  let b := V5SignSearch.bitBudget D M
  let I (p : ℕ) (u : Mem) := Safe W u ∧ u.index 98=p ∧ u.data 107=(2 : ℚ)^p ∧
    (∀ i, i≠107 → u.data i=m.data i) ∧ ∀ i, i≠98 → u.index i=m.index i
  obtain ⟨t,rt,_,tb,_,tf,ti⟩ := loop_invariant_exact
    (c := .scalarLT 107 106) (body := Block.straight [.add 107 107 107,.incr 98 98])
    I m b 2 ⟨hm,zero,by simpa using power,fun _ _ => rfl,fun _ _ => rfl⟩
    (by
      intro j hj u ⟨hu,uj,up,ud,ui⟩
      have lt : (2 : ℕ)^j < threshold D M := lt_of_not_ge fun hn =>
        (Nat.not_le_of_lt hj) (V5SignSearch.bitBudget_minimal D M j hn)
      have go : (Cond.scalarLT 107 106).test u=true := by
        simp [Cond.test,up,ud 106 (by decide),x]
        exact_mod_cast lt
      let s := u.putData 107 (u.data 107+u.data 107)
      let v := s.putIndex 98 (s.index 98+1)
      have nv : u.data 107+u.data 107=(2 : ℚ)^(j+1) := by rw [up,pow_succ]; ring
      have small : 2^(j+1) ≤ 2^expCap D M := Nat.pow_le_pow_right (by decide)
        ((show j+1 ≤ b by omega).trans (exp_le D M))
      have sv : Safe W s := put_safe hu _ (by
        rw [nv]
        simpa using shortNat small wide)
      refine ⟨go,v,(op_add u 107 107 107 hu sv).seq ((op_incr s 98 98 sv sv).seq (.skip sv)),
        sv,by simp [v,s,uj],by simp [v,s,nv],?_,?_⟩
      · intro i h; simp [v,s,h,ud i h]
      · intro i h; simp [v,s,h,ui i h]) (by
        intro u ⟨hu,_,up,ud,_⟩
        refine ⟨?_,hu⟩
        have le₀ : (threshold D M : ℚ) ≤ (2 : ℚ)^b := by exact_mod_cast V5SignSearch.bitBudget_spec D M
        simp [Cond.test,up,ud 106 (by decide),x,not_lt.mpr le₀])
  exact ⟨t,by simpa [testQuota,Nat.mul_comm] using rt,tb,tf,ti⟩

private theorem zero_list (slots : List ℕ) (W : ℕ) (m : Mem) (hm : Safe W m) (hW : 3 ≤ W) :
    ∃ t, Block.Eval (Safe W) (Block.straight (slots.map (fun i => .const i 0))) m slots.length t ∧
      t.index=m.index ∧ ∀ i,t.data i=if i∈slots then 0 else m.data i := by
  classical
  induction slots generalizing m with
  | nil => exact ⟨m,.skip hm,rfl,by simp⟩
  | cons j js ih =>
    let s := m.putData j 0
    have hs : Safe W s := put_safe hm _ (zeroSafe hW)
    obtain ⟨t,r,idx,data⟩ := ih s hs
    have e : Block.Eval (Safe W) (.op (.const j 0)) m 1 s := op_const m j 0 hm hs
    refine ⟨t,by simpa [Block.straight,Nat.one_add] using e.seq r,idx,?_⟩
    intro i
    rw [data]
    by_cases h : i∈js
    · simp [h]
    · by_cases e : i=j <;> simp [s,h,e]

private theorem quota_clock (D M : ℕ) :
    4*((3*D+1)*(M*M)+1)+4*(8*D*M)+6*(3*D+1)+4*V5SignSearch.bitBudget D M+24 ≤ 
      polynomialQuota.eval (D+M) := by
  let x := D+M+1
  let h := 3*D+1
  have xpos : 0 < x := by dsimp [x]; omega
  have dx : D ≤ x := by dsimp [x]; omega
  have mx : M ≤ x := by dsimp [x]; omega
  have tx : M+1 ≤ x := by dsimp [x]; omega
  have hh : h ≤ 4*x := by dsimp [h]; omega
  have hc : h+2*(M+1)+1 ≤ 7*x := by omega
  have hxx : x ≤ x^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ xpos
  have h23 : x^2 ≤ x^3 := Nat.pow_le_pow_right xpos (by decide)
  have h35 : x^3 ≤ x^5 := Nat.pow_le_pow_right xpos (by decide)
  have hp : 1 ≤ x^2 := Nat.one_le_pow _ _ (by omega)
  have hh2 : h*h ≤ 16*x^2 := by
    calc
      _ ≤ (4*x)*(4*x) := Nat.mul_le_mul hh hh
      _ = _ := by ring
  have hhc : h*(h+2*(M+1)+1) ≤ 28*x^2 := by
    calc
      _ ≤ (4*x)*(7*x) := Nat.mul_le_mul hh hc
      _ = _ := by ring
  have he : V5SignSearch.bitBudget D M ≤ 64*x^2 := (exp_le D M).trans (by
    change 5+D+h*h+h*(h+2*(M+1)+1)+(M+1) ≤ _
    omega)
  have f : h*(M*M) ≤ 4*x^3 := by
    calc
      _ ≤ (4*x)*(x*x) := Nat.mul_le_mul hh (Nat.mul_le_mul mx mx)
      _ = _ := by ring
  have s : 8*D*M ≤ 8*x^2 := by
    calc
      _ ≤ 8*x*x := Nat.mul_le_mul (Nat.mul_le_mul_left _ dx) mx
      _ = _ := by ring
  change 4*(h*(M*M)+1)+4*(8*D*M)+6*h+4*V5SignSearch.bitBudget D M+24 ≤ _
  simp [polynomialQuota, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, ← show x=D+M+1 by rfl]
  omega

private theorem threshold_formula (D M : ℕ) :
    threshold D M=(partialWitness ((3*D+1)*(M*M)+1) (3*D+1)+1)*(8*D*M) := by
  unfold threshold V5SignSearch.ballScale V5SignSearch.witnessCap partialWitness
  simp only [pow_two]
  ring

set_option maxHeartbeats 900000 in
theorem exact_quota (D M W : ℕ) (m : Mem) (dim : 2 ≤ D) (nonempty : 1 ≤ M)
    (ws : Safe W m) (wide : quotaWidth D M ≤ W)
    (h : m.index 50=3*D+1) (factor : m.index 56=(3*D+1)*(M*M)+1)
    (scale : m.index 57=8*D*M) :
    ∃ t, (Fragment.ofBlock quotaBlock).Run (fun q : ℚ => ratBits q ≤ W) m
      (polynomialQuota.eval (D+M)) t ∧ t.index 98=V5SignSearch.bitBudget D M ∧
      (∀ i, i≠98 → i≠172 → t.index i=m.index i) ∧
      (∀ i, i < 102 ∨ 109 < i → t.data i=m.data i) ∧ (∀ i, 102 ≤ i → i ≤ 109 → t.data i=0) := by
  let N := 3*D+1
  let B := N*(M*M)+1
  let S := 8*D*M
  let E := expCap D M
  let V := partialWitness B N
  have Q : threshold D M=(V+1)*S := threshold_formula D M
  have pS : 0 < S := by dsimp [S]; positivity
  have pB : 0 < B := by dsimp [B]; omega
  have pN : 0 < N := by dsimp [N]; omega
  have pV : 0 < V := Nat.mul_pos (Nat.factorial_pos _) (pow_pos pB _)
  have wV : V+1 ≤ 2^E := ((Nat.le_mul_of_pos_right _ pS).trans Q.ge).trans (threshold_le D M)
  have wV' : V ≤ 2^E := (Nat.le_succ V).trans wV
  have wS : S ≤ 2^E := ((Nat.le_mul_of_pos_left _ (by omega : 0 < V+1)).trans Q.ge).trans (threshold_le D M)
  have wN : N ≤ 2^E := (Nat.self_le_factorial N).trans
    ((Nat.le_mul_of_pos_right (Nat.factorial N) (pow_pos pB N)).trans wV')
  have wB : B ≤ 2^E := by
    have hB : B ≤ B^N := by
      have hh := Nat.pow_le_pow_right pB (show 1 ≤ N by omega)
      simpa only [pow_one] using hh
    exact hB.trans ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans (by omega : V ≤ 2^E))
  have wide1 : 3+2*E ≤ W := wide
  have wide0 : 3 ≤ W := by omega
  have one : ratBits (1 : ℚ) ≤ W := by
    simpa using shortNat (Nat.one_le_pow E 2 (by decide)) wide1
  let a := m.putData 104 1
  have sa : Safe W a := put_safe ws _ one
  have ea : Block.Eval (Safe W) (.op (.const 104 1)) m 1 a := op_const m 104 1 ws sa
  obtain ⟨b,eb,bval,bdf,bix⟩ := cast_index_correct 102 56 B E W a sa (by decide) (by decide) factor (by simp [a]) wB wide1
  obtain ⟨c,ec,cval,cdf,cix⟩ := cast_index_correct 109 57 S E W b eb.safe_end (by decide) (by decide)
    ((bix 57 (by decide)).trans scale) ((bdf 104 (by decide)).trans (by simp [a])) wS wide1
  let d₁ := c.putData 103 0
  let d := d₁.putData 105 1
  have sd₁ : Safe W d₁ := put_safe ec.safe_end _ (zeroSafe wide0)
  have sd : Safe W d := put_safe sd₁ _ one
  have ed : Block.Eval (Safe W) (Block.straight [.const 103 0,.const 105 1]) c 2 d :=
    (op_const c 103 0 ec.safe_end sd₁).seq ((op_const d₁ 105 1 sd₁ sd).seq (.skip sd))
  have cIdx (i : ℕ) (hi : i≠172) : c.index i=m.index i := (cix i hi).trans (bix i hi)
  have u104 : c.data 104=1 := (cdf 104 (by decide)).trans ((bdf 104 (by decide)).trans (by simp [a]))
  obtain ⟨u,eu,uV,ud,ui⟩ := witness_correct N B E W d sd ((cIdx 50 (by decide)).trans h)
    (by simp [d,d₁,cdf 102 (by decide),bval]) (by simp [d,d₁])
    (by simp [d,d₁,u104]) (by simp [d]) (by omega) wN (by omega) wide1
  let v₁ := u.putData 106 ((V+1 : ℕ) : ℚ)
  let v₂ := v₁.putData 106 (threshold D M : ℚ)
  let v₃ := v₂.putData 107 1
  let v := v₃.putIndex 98 0
  have sv₁ : Safe W v₁ := put_safe eu.safe_end _ (shortNat wV wide1)
  have sv₂ : Safe W v₂ := put_safe sv₁ _ (shortNat (threshold_le D M) wide1)
  have sv₃ : Safe W v₃ := put_safe sv₂ _ one
  have hu104 : u.data 104=1 := (ud 104 (by decide) (by decide)).trans (by simp [d,d₁,u104])
  have hu109 : u.data 109=(S : ℚ) := (ud 109 (by decide) (by decide)).trans (by simp [d,d₁,cval])
  have ev₁ : Block.Eval (Safe W) (.op (.add 106 105 104)) u 1 v₁ := by
    have eq : u.data 105+u.data 104=((V+1 : ℕ) : ℚ) := by rw [uV,hu104,Nat.cast_add,Nat.cast_one]
    simpa only [eq] using op_add u 106 105 104 eu.safe_end (by simpa only [eq] using sv₁)
  have ev₂ : Block.Eval (Safe W) (.op (.mul 106 106 109)) v₁ 1 v₂ := by
    have eq : v₁.data 106*v₁.data 109=(threshold D M : ℚ) := by
      simp [v₁,hu109,Q,Nat.cast_mul]
    simpa only [eq] using op_mul v₁ 106 106 109 sv₁ (by simpa only [eq] using sv₂)
  have ev₃ : Block.Eval (Safe W) (.op (.const 107 1)) v₂ 1 v₃ := op_const v₂ 107 1 sv₂ sv₃
  have ev₄ : Block.Eval (Safe W) (.op (.addrConst 98 0)) v₃ 1 v := op_addrConst v₃ 98 0 sv₃ sv₃
  have ev : Block.Eval (Safe W) (Block.straight [.add 106 105 104,.mul 106 106 109,.const 107 1,.addrConst 98 0]) u 4 v :=
    ev₁.seq (ev₂.seq (ev₃.seq (ev₄.seq (.skip sv₃))))
  obtain ⟨z,ez,z98,zdf,zix⟩ := test_quota_correct D M W v sv₃ wide
    (by simp [v,v₃,v₂]) (by simp [v,v₃]) (by simp [v])
  let slots := (List.range 8).map (fun i => 102+i)
  obtain ⟨t,et,ti,td⟩ := zero_list slots W z ez.safe_end wide0
  have slots_len : slots.length=8 := by simp [slots]
  have et' : Block.Eval (Safe W) (Block.straight ((List.range 8).map (fun i => .const (102+i) 0))) z 8 t := by
    simpa [slots,List.map_map,Function.comp_def] using et
  have run := ea.seq (eb.seq (ec.seq (ed.seq (eu.seq (ev.seq (ez.seq et'))))))
  refine ⟨t,?_,(congrFun ti 98).trans z98,?_,?_,?_⟩
  · change (Fragment.ofBlock _).Run _ m _ t
    apply (Fragment.Run.ofBlock (b:=quotaBlock) run).mono
    have hh := quota_clock D M
    change 4*B+4*S+6*N+4*V5SignSearch.bitBudget D M+24 ≤ _ at hh
    omega
  · intro j h98 h172
    rw [show t.index j=z.index j from congrFun ti j, zix j h98]
    exact (show v.index j=u.index j by simp [v,v₃,v₂,v₁,h98]).trans ((ui j h172).trans (cIdx j h172))
  · intro j hj
    have outside : j∉slots := by
      intro hh
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hh
      simp at hk
      omega
    have zext := zdf j (by omega)
    have uext := ud j (by omega) (by omega)
    have cext := cdf j (by omega)
    have bext := bdf j (by omega)
    have neq : j≠103 ∧ j≠105 ∧ j≠106 ∧ j≠107 ∧ j≠104 := by omega
    obtain ⟨e103,e105,e106,e107,e104⟩ := neq
    simp [td j,outside,zext,v,v₃,v₂,v₁,e106,e107,uext,d,d₁,e103,e105,cext,bext,a,e104]
  · intro j lo hi
    have member : j∈slots := List.mem_map.mpr ⟨j-102,List.mem_range.mpr (by omega),by omega⟩
    simp [td j,member]

structure MovesSafe (a : List (ℕ × ℕ)) : Prop where
  destinations : (a.map Prod.fst).Nodup
  count : ∀ x ∈ a, x.1 ≠ 173 ∧ x.1 ≠ 236 ∧ x.2 ≠ 173
  sources : ∀ x ∈ a, ∀ y ∈ a, x.1 ≠ y.2

theorem relocate_correct (a : List (ℕ × ℕ)) (W : ℕ) (m : Mem) (safe : Safe W m) (ports : MovesSafe a) :
    ∃ t, Block.Eval (Safe W) (relocate a) m (relocateCost a m) t ∧ t.data=m.data ∧
      (∀ x ∈ a, t.index x.1 = m.index 236 + m.index x.2) ∧
      (∀ j, j ≠ 173 → j ∉ a.map Prod.fst → t.index j = m.index j) := by
  induction a generalizing m with
  | nil =>
    exact ⟨m,.skip safe,rfl,by simp,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨dest,count⟩ := x
    have here : (dest,count) ∈ (dest,count)::xs := List.mem_cons_self
    obtain ⟨d173,d236,c173⟩ := ports.count (dest,count) here
    have dc := ports.sources (dest,count) here (dest,count) here
    obtain ⟨s,hRun,hData,_,hDest,hFrame⟩ := seekBlock_correct (fun q : ℚ => ratBits q ≤ W)
      m 236 dest 173 count (m.index count) d173 dc c173.symm rfl safe
    have hRest (x : ℕ × ℕ) (hx : x ∈ xs) : s.index x.2 = m.index x.2 := by
      have hx' := List.mem_cons_of_mem (dest,count) hx
      exact hFrame x.2 (ports.count x hx').2.2 (ports.sources (dest,count) here x hx').symm
    have h236 : s.index 236 = m.index 236 := hFrame 236 (by decide) d236.symm
    have dstProof := List.nodup_cons.mp (show (dest::xs.map Prod.fst).Nodup from ports.destinations)
    obtain ⟨t,qRun,td,v,fr⟩ := ih s hRun.safe_end
      ⟨dstProof.2,fun x hx => ports.count x (List.mem_cons_of_mem _ hx),
        fun x hx y hy => ports.sources x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    have restCost : relocateCost xs s = relocateCost xs m := by
      unfold relocateCost
      congr 1
      exact List.map_congr_left (fun x hx => by rw [hRest x hx])
    refine ⟨t,?_,td.trans hData,?_,?_⟩
    · rw [restCost] at qRun
      simpa only [relocate,relative,seekBlock,relocateCost,List.map_cons,List.sum_cons] using hRun.seq qRun
    · intro x hx
      rcases List.mem_cons.mp hx with he | hr
      · subst x
        exact (fr dest d173 dstProof.1).trans hDest
      · rw [v x hr,h236,hRest x hr]
    · intro j h173 hj
      have hf : j ≠ dest ∧ j ∉ xs.map Prod.fst := by simpa using hj
      exact (fr j h173 hf.2).trans (hFrame j h173 hf.1)


theorem primitive_correct (D F a c W : ℕ) (m : Mem) (safe : Safe W m)
    (dim : m.index 0 = D) (factorBase : m.index 236 = F) (nameBase : m.index 141 = F+D)
    (signedBase : m.index 4 = a) (centerBase : m.index 6 = c) (lo : 232 ≤ a) (sep : a+D ≤ F) :
    ∃ t, Block.Eval (Safe W) primitiveBlock m (10*D+6) t ∧ t.data=m.data ∧
      (∀ i < D, t.index (primitive F D+i) = factor F i ∧ t.index (factor F i) = a+i ∧ t.index (a+i)=c+i) ∧
      (∀ i, (i < 156 ∨ 160 < i) → (i < a ∨ a+D ≤ i) → (i < F ∨ F+2*D ≤ i) → t.index i=m.index i) := by
  let P := fun q : ℚ => ratBits q ≤ W
  let start := [Boot.AddressOp.copy 156 236,.copy 157 141,.copy 158 4,.copy 159 6]
  let s := Boot.applyOps start m
  let I (j : ℕ) (u : Mem) := u.data=m.data ∧ u.index 160=j ∧
    u.index 156=F+j ∧ u.index 157=F+D+j ∧ u.index 158=a+j ∧ u.index 159=c+j ∧
    (∀ i < j, u.index (F+D+i)=F+i ∧ u.index (F+i)=a+i ∧ u.index (a+i)=c+i) ∧
    (∀ i, (i < 156 ∨ 160 < i) → (i < a ∨ a+j ≤ i) → (i < F ∨ F+j ≤ i) →
      (i < F+D ∨ F+D+j ≤ i) → u.index i=m.index i)
  have rs := Boot.ops_spec P start m safe
  have init : I 0 (s.putIndex 160 0) := by
    refine ⟨by simp [s],by simp,?_,?_,?_,?_,by omega,?_⟩
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply,factorBase]
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply,nameBase]
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply,signedBase]
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply,centerBase]
    · intro i hs _ _ _
      have ne : i ≠ 156 ∧ i ≠ 157 ∧ i ≠ 158 ∧ i ≠ 159 ∧ i ≠ 160 := by omega
      obtain ⟨h156,h157,h158,h159,h160⟩ := ne
      simp [s,start,Boot.applyOps,Boot.AddressOp.apply,h156,h157,h158,h159,h160]
  obtain ⟨t, rt, hd, _, _, _, _, _, cells, fr⟩ := forRange_invariant_exact
    (body := Boot.program primOps) 160 0 D 7 I s rs.safe_end init
    (by
      intro j u h
      exact ⟨fun i => by rw [congrFun h.1 i]; exact safe i, h.2.1, (h.2.2.2.2.2.2.2 0 (by omega) (by omega) (by omega) (by omega)).trans dim⟩)
    (by
      intro j hj u ⟨du,uj,f,g,b,z,old,uf⟩
      let v := Boot.applyOps primOps u
      have uv : u.AllData P := fun i => by rw [congrFun du i]; exact safe i
      have ev := Boot.ops_spec P primOps u uv
      have af : a+j ≠ F+j := by omega
      have ag : a+j ≠ F+D+j := by omega
      have fg : F+j ≠ F+D+j := by omega
      have low (i : ℕ) (hi : i < 232) : i ≠ a+j ∧ i ≠ F+j ∧ i ≠ F+D+j := by omega
      have l156 := low 156 (by decide)
      have l157 := low 157 (by decide)
      have l158 := low 158 (by decide)
      have l159 := low 159 (by decide)
      let v0 := ((u.putIndex (F+D+j) (F+j)).putIndex (F+j) (a+j)).putIndex (a+j) (c+j)
      have vv : v = ((((v0.putIndex 156 (F+j+1)).putIndex 157 (F+D+j+1)).putIndex 158 (a+j+1)).putIndex 159 (c+j+1)) := by
        simp [v,v0,primOps,Boot.applyOps,Boot.AddressOp.apply, f,g,b,z,
          l156.1,l156.2.1,l156.2.2,l157.1,l157.2.1,l157.2.2,
          l158.1,l158.2.1,l158.2.2,l159.1,l159.2.1,l159.2.2]
      have keep (i : ℕ) (hs : i < 156 ∨ 160 < i) (ha : i ≠ a+j) (hf : i ≠ F+j) (hg : i ≠ F+D+j) :
          (v.putIndex 160 (v.index 160+1)).index i = u.index i := by
        have ne : i ≠ 156 ∧ i ≠ 157 ∧ i ≠ 158 ∧ i ≠ 159 ∧ i ≠ 160 := by omega
        obtain ⟨h156,h157,h158,h159,h160⟩ := ne
        simp [vv,v0,h156,h157,h158,h159,h160,ha,hf,hg]
      have vv160 : v.index 160=j := by
        have h := low 160 (by decide)
        simp [vv,v0,h.1,h.2.1,h.2.2,uj]
      refine ⟨v,ev,by simpa [v] using du,by simp [vv160],?_,?_,?_,?_,?_ ,?_⟩
      · simp [vv,Nat.add_assoc]
      · simp [vv,Nat.add_assoc]
      · simp [vv,Nat.add_assoc]
      · simp [vv,Nat.add_assoc]
      · intro i hi
        by_cases eq : i=j
        · subst i
          have hG : 160 < F+D+j := by omega
          have hF : 160 < F+j := by omega
          have hA : 160 < a+j := by omega
          have outside (x : ℕ) (hx : 160 < x) : x ≠ 156 ∧ x ≠ 157 ∧ x ≠ 158 ∧ x ≠ 159 ∧ x ≠ 160 := by omega
          obtain ⟨g0,g1,g2,g3,g4⟩ := outside _ hG
          obtain ⟨f0,f1,f2,f3,f4⟩ := outside _ hF
          obtain ⟨a0,a1,a2,a3,a4⟩ := outside _ hA
          refine ⟨?_,?_,?_⟩ <;> simp only [vv,v0]
          all_goals repeat' first | rw [Memory.putIndex_same] | rw [Memory.putIndex_ne _ (by omega) _]
        · have hlt : i<j := by omega
          have hg := keep (F+D+i) (by omega) (by omega) (by omega) (by omega)
          have hf := keep (F+i) (by omega) (by omega) (by omega) (by omega)
          have ha := keep (a+i) (by omega) (by omega) (by omega) (by omega)
          rw [hg,hf,ha]
          exact old i hlt
      · intro i hs ha hf hg
        rw [keep i hs (by omega) (by omega) (by omega)]
        exact uf i hs (by omega) (by omega) (by omega))
  refine ⟨t,?_,hd,?_,?_⟩
  · rw [show 10*D+6=4+(D*(7+3)+2) by omega]
    exact rs.seq rt
  · simpa [primitive,factor] using cells
  · intro i hs ha hf
    exact fr i hs ha (by omega) (by omega)


theorem path_correct (d h p n left headers rows W : ℕ) (m : Mem) (safe : Safe W m)
    (de : d < 171) (he : h < 171) (pe : p < 171)
    (count : m.index 76 = n) (stride : m.index 84 = n+1)
    (d₀ : m.index d = left) (h₀ : m.index h = headers) (p₀ : m.index p = rows)
    (lo : 232 ≤ left) (apart : left+n ≤ headers) :
    ∃ t, Block.Eval (Safe W) (pathBlock d h p) m (pathCost n) t ∧ t.data = m.data ∧
      (∀ i < n, t.index (left+i) = headers+2*i ∧ t.index (headers+2*i) = rows+(n+1)*i ∧
        t.index (headers+2*i+1) = 0) ∧
      (∀ i, (i < 171 ∨ 178 < i) → (i < left ∨ left+n ≤ i) →
        (i < headers ∨ headers+2*n ≤ i) → t.index i=m.index i) := by
  let P := fun q : ℚ => ratBits q ≤ W
  let start := [Boot.AddressOp.copy 175 d,.copy 176 h,.copy 177 p,.set 171 0]
  let s := Boot.applyOps start m
  let I (j : ℕ) (u : Mem) := u.data=m.data ∧ u.index 178=j ∧ u.index 171=0 ∧
    u.index 175=left+j ∧ u.index 176=headers+2*j ∧ u.index 177=rows+(n+1)*j ∧
    (∀ i < j, u.index (left+i)=headers+2*i ∧ u.index (headers+2*i)=rows+(n+1)*i ∧
      u.index (headers+2*i+1)=0) ∧
    (∀ i, (i < 171 ∨ 178 < i) → (i < left ∨ left+j ≤ i) →
      (i < headers ∨ headers+2*j ≤ i) → u.index i=m.index i)
  have rs := Boot.ops_spec P start m safe
  have init : I 0 (s.putIndex 178 0) := by
    have hsrc : h ≠ 175 := by omega
    have psrc : p ≠ 175 ∧ p ≠ 176 := by omega
    refine ⟨by simp [s],by simp,?_,?_,?_,?_,by omega,?_⟩
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply]
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply,d₀]
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply,hsrc,h₀]
    · simp [s,start,Boot.applyOps,Boot.AddressOp.apply,psrc.1,psrc.2,p₀]
    · intro i ri _ _
      have ne : i ≠ 171 ∧ i ≠ 175 ∧ i ≠ 176 ∧ i ≠ 177 ∧ i ≠ 178 := by omega
      obtain ⟨f171,f175,f176,f177,f178⟩ := ne
      simp [s,start,Boot.applyOps,Boot.AddressOp.apply,f171,f175,f176,f177,f178]
  obtain ⟨t,rt,hd,_,_,_,_,_,done,frame⟩ := forRange_invariant_exact
    (body := .seq (Boot.program pathOps) (seekBlock 177 177 174 84)) 178 76 n (9+4*(n+1)) I s rs.safe_end init
    (by
      intro j u iu
      have cnt := iu.2.2.2.2.2.2.2 76 (by omega) (by omega) (by omega)
      exact ⟨fun i => by rw [congrFun iu.1 i]; exact safe i,iu.2.1,cnt.trans count⟩)
    (by
      intro j hj u ⟨du,uj,z,dBase,hBase,pBase,old,uf⟩
      let v := Boot.applyOps pathOps u
      have uv : u.AllData P := fun i => by rw [congrFun du i]; exact safe i
      have ev := Boot.ops_spec P pathOps u uv
      have disjoint : left+j ≠ headers+2*j ∧ left+j ≠ headers+2*j+1 := by omega
      have hjd (i : ℕ) (hi : i < 232) : i ≠ left+j ∧ i ≠ headers+2*j ∧ i ≠ headers+2*j+1 := by omega
      have l171 := hjd 171 (by decide)
      have l175 := hjd 175 (by decide)
      have l176 := hjd 176 (by decide)
      have l177 := hjd 177 (by decide)
      let v0 := ((u.putIndex (left+j) (headers+2*j)).putIndex (headers+2*j) (rows+(n+1)*j)).putIndex (headers+2*j+1) 0
      have vv : v = (v0.putIndex 176 (headers+2*j+1+1)).putIndex 175 (left+j+1) := by
        simp [v,v0,pathOps,Boot.applyOps,Boot.AddressOp.apply,dBase,hBase,pBase,z,
          l171.1,l171.2.1,l175.1,l175.2.1,l175.2.2,l176.1,l176.2.1,l176.2.2,l177.1]
        simp only [Memory.putIndex, ← Function.update_comm l176.2.2, Function.update_idem]
      have vs : v.index 84 = n+1 := by
        have h84 := hjd 84 (by decide)
        simp [vv,v0,h84.1,h84.2.1,h84.2.2,uf 84 (by omega) (by omega) (by omega),stride]
      obtain ⟨w,ew,wd,_,wPtr,wKeep⟩ := seekBlock_correct P v 177 177 174 84 (n+1) (by decide) (by decide) (by decide) vs ev.safe_end
      have wd' : w.data=m.data := wd.trans ((Boot.ops_data pathOps u).trans du)
      have keep (i : ℕ) (hs : i < 171 ∨ 178 < i) (hd : i ≠ left+j) (hh : i ≠ headers+2*j)
          (hh' : i ≠ headers+2*j+1) : (w.putIndex 178 (w.index 178+1)).index i = u.index i := by
        have ne : i ≠ 174 ∧ i ≠ 175 ∧ i ≠ 176 ∧ i ≠ 177 ∧ i ≠ 178 := by omega
        obtain ⟨f174,f175,f176,f177,f178⟩ := ne
        simp [wKeep i f174 f177,vv,v0,f175,f176,f178,hd,hh,hh']
      have it : w.index 178 = j := by
        have hr := hjd 178 (by decide)
        simp [wKeep 178 (by decide) (by decide),vv,v0,hr.1,hr.2.1,hr.2.2,uj]
      have body : Block.Eval (Safe W) (.seq (Boot.program pathOps) (seekBlock 177 177 174 84)) u (9+4*(n+1)) w := by
        rw [show 9+4*(n+1)=6+(4*(n+1)+3) by omega]
        exact ev.seq ew
      refine ⟨w,body,wd',by simp [it],?_,?_,?_,?_,?_,?_⟩
      · simp [wKeep 171 (by decide) (by decide),vv,v0,l171.1,l171.2.1,l171.2.2,z]
      · simp [wKeep 175 (by decide) (by decide),vv,Nat.add_assoc]
      · simp [wKeep 176 (by decide) (by decide),vv]; omega
      · have ptr : v.index 177 = u.index 177 := by
          rw [vv]
          dsimp only [v0]
          repeat' rw [Memory.putIndex_ne _ (by omega) _]
        simp [wPtr,ptr,pBase,Nat.mul_succ,Nat.add_assoc]
      · intro i hi
        by_cases same : i=j
        · subst i
          have hs (i : ℕ) (hx : 232 ≤ i) : i ≠ 174 ∧ i ≠ 175 ∧ i ≠ 176 ∧ i ≠ 177 ∧ i ≠ 178 := by omega
          obtain ⟨d174,d175,d176,d177,d178⟩ := hs (left+j) (by omega)
          obtain ⟨h174,h175,h176,h177,h178⟩ := hs (headers+2*j) (by omega)
          obtain ⟨e174,e175,e176,e177,e178⟩ := hs (headers+2*j+1) (by omega)
          simp [wKeep (left+j) d174 d177,wKeep (headers+2*j) h174 h177,wKeep (headers+2*j+1) e174 e177,
            vv,v0,d175,d176,d178,h175,h176,h178,e175,e176,e178,disjoint.1,disjoint.2]
        · rw [keep (left+i) (by omega) (by omega) (by omega) (by omega),
              keep (headers+2*i) (by omega) (by omega) (by omega) (by omega),
              keep (headers+2*i+1) (by omega) (by omega) (by omega) (by omega)]
          exact old i (by omega)
      · intro i hs hd hh
        rw [keep i hs (by omega) (by omega) (by omega)]
        exact uf i hs (by omega) (by omega))
  refine ⟨t,?_,hd,done,frame⟩
  rw [show pathCost n=4+(n*((9+4*(n+1))+3)+2) by unfold pathCost; ring]
  exact rs.seq rt


abbrev Env := Fin 112 → ℕ

def initialMemory (m : Mem) : Mem := Boot.applyOps initialOps m

def initialEnv (D M n k : ℕ) : Env := fun i =>
  if i=0 then D else if i=1 then M else if i=2 then k else if i=76 then n else 0

def preOutput (D M n k : ℕ) : Env := prePlan.output (initialEnv D M n k)
def maxOutput (x : Env) : Env := Function.update x 64 (max (x 60) (max (x 61) (max (x 62) (x 63))))
def quotaOutput (D M n k : ℕ) : Env := Function.update (preOutput D M n k) 98 (V5SignSearch.bitBudget D M)
def scheduleOutput (D M n k : ℕ) : Env := postPlan.output (maxOutput (quotaOutput D M n k))

noncomputable def scheduleClock (d : ℕ) : ℕ := 125 +
  prePlan.budget.eval (d+1)+polynomialQuota.eval d+postPlan.budget.eval (planEnd.eval d)

structure Offsets (D n : ℕ) (m : Mem) : Prop where
  prim : m.index 73=2*D
  right : m.index 74=2*D+n
  leftHeader : m.index 75=2*D+2*n
  rightHeader : m.index 77=2*D+4*n
  leftHead : m.index 79=2*D+6*n
  rightHead : m.index 81=2*D+6*n+n*(n+1)
  costs : m.index 83=D+n
  step : m.index 84=n+1


private theorem zero_header_read (rows : List ℕ) (m : Mem) (j : ℕ) :
    (Boot.applyOps (rows.map (fun i => .set i 0)) m).index j = if j ∈ rows then 0 else m.index j := by
  induction rows generalizing m with
  | nil => rfl
  | cons i rows ih =>
    change (Boot.applyOps (rows.map (fun i => .set i 0)) (m.putIndex i 0)).index j = _
    rw [ih]
    by_cases hx : j ∈ rows
    · simp [hx]
    · by_cases hi : j = i <;> simp [hi,hx]

private theorem initial_read (D M n k F p : ℕ) (m : Mem) (entry : Inputs D M n k F p m) :
    (∀ i : Fin 112, (initialMemory m).index i = initialEnv D M n k i) ∧
    (∀ i, 232 ≤ i → (initialMemory m).index i = m.index i) := by
  let zeroes := (List.range 112).map (fun i => Boot.AddressOp.set i 0)
  let z := Boot.applyOps zeroes m
  have zLow (i : ℕ) (hi : i < 112) : z.index i = 0 := by
    change (Boot.applyOps ((List.range 112).map (fun i => .set i 0)) m).index i = 0
    rw [zero_header_read,ite_eq_left (List.mem_range.mpr hi)]
  have zHigh (i : ℕ) (hi : 112 ≤ i) : z.index i = m.index i := by
    change (Boot.applyOps ((List.range 112).map (fun i => .set i 0)) m).index i = m.index i
    rw [zero_header_read,ite_eq_right (fun h => by have := List.mem_range.mp h; omega)]
  obtain ⟨i232,i233,i234,i235,_,_⟩ := entry
  have base : initialMemory m = (((z.putIndex 0 D).putIndex 1 M).putIndex 76 n).putIndex 2 k := by
    let z0 := z.putIndex 0 (z.index 232)
    let z1 := z0.putIndex 1 (z0.index 233)
    let z2 := z1.putIndex 76 (z1.index 234)
    change z2.putIndex 2 (z2.index 235) = _
    simp [z2,z1,z0,zHigh 232 (by decide),zHigh 233 (by decide),zHigh 234 (by decide),zHigh 235 (by decide),i232,i233,i234,i235]
  constructor
  · intro i
    have vlo := zLow i.val i.isLt
    by_cases e0 : i=0
    · subst i; simp [base,initialEnv]
    by_cases e1 : i=1
    · subst i; simp [base,initialEnv]
    by_cases e2 : i=2
    · subst i; simp [base,initialEnv]
    by_cases e76 : i=76
    · subst i; simp [base,initialEnv]
    have nev (a : Fin 112) (h : i ≠ a) : i.val ≠ a.val := fun x => h (Fin.ext x)
    have h0 : i.val ≠ 0 := nev 0 e0
    have h1 : i.val ≠ 1 := nev 1 e1
    have h2 : i.val ≠ 2 := nev 2 e2
    have h76 : i.val ≠ 76 := nev 76 e76
    simp [base,initialEnv,e0,e1,e2,e76,h0,h1,h2,h76,vlo]
  · intro i lo
    have eq : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 76 := by omega
    obtain ⟨h0,h1,h2,h76⟩ := eq
    simp [base,h0,h1,h2,h76,zHigh i (by omega)]

private theorem endBudget_correct (plan : Plan) (e : Env) (B : ℕ) (he : ∀ i, e i ≤ B) :
    ∀ i, plan.output e i ≤ (endBudget plan).eval B := by
  induction plan generalizing e B with
  | nil => simpa [HeaderPlan.output,endBudget] using he
  | cons row rest ih =>
    obtain ⟨dst,t⟩ := row
    let aux := Function.update e dst (t.value e)
    have hh (i : Fin 112) : aux i ≤ B+t.boundValue.eval B := by
      by_cases eq : i=dst
      · subst i; simpa [aux] using (t.value_le e B he).trans (Nat.le_add_left _ _)
      · simpa [aux,eq] using (he i).trans (Nat.le_add_right _ _)
    simpa [HeaderPlan.output,endBudget,Polynomial.eval_comp,aux] using ih aux _ hh

private theorem max_step_correct (d a b W : ℕ) (m : Mem) (safe : Safe W m) :
    ∃ k ≤ 3, Block.Eval (Safe W) (maxStep d a b) m k (m.putIndex d (max (m.index a) (m.index b))) := by
  by_cases h : m.index a < m.index b
  · have c : (Cond.addrLT a b).test m=true := by simp [Cond.test,h]
    rw [max_eq_right h.le]
    exact ⟨3,le_rfl,.branchTrue (b := .op (.addrCopy d a)) c (op_addrCopy m d b safe safe)⟩
  · have c : (Cond.addrLT a b).test m=false := by simp [Cond.test,h]
    rw [max_eq_left (Nat.le_of_not_gt h)]
    exact ⟨2,by decide,.branchFalse (a := .op (.addrCopy d b)) c (op_addrCopy m d a safe safe)⟩

private theorem maxima_correct (W : ℕ) (m : Mem) (safe : Safe W m) :
    let z := m.putIndex 64 (max (m.index 60) (max (m.index 61) (max (m.index 62) (m.index 63))))
    ∃ k ≤ 9, Block.Eval (Safe W) maxima m k z := by
  let u := m.putIndex 64 (max (m.index 62) (m.index 63))
  let v := u.putIndex 64 (max (u.index 61) (u.index 64))
  obtain ⟨a,ha,ea⟩ := max_step_correct 64 62 63 W m safe
  obtain ⟨b,hb,eb⟩ := max_step_correct 64 61 64 W u (show Safe W u from safe)
  obtain ⟨c,hc,ec⟩ := max_step_correct 64 60 64 W v (show Safe W v from safe)
  have same : v.putIndex 64 (max (v.index 60) (v.index 64)) =
      m.putIndex 64 (max (m.index 60) (max (m.index 61) (max (m.index 62) (m.index 63)))) := by
    simp [v,u,Memory.putIndex,Function.update_idem]
  refine ⟨a+(b+c),by omega,?_⟩
  rw [← same]
  exact ea.seq (eb.seq ec)

private theorem pre_quota_inputs (D M n k : ℕ) :
    preOutput D M n k 50 = 3*D+1 ∧ preOutput D M n k 56 = (3*D+1)*(M*M)+1 ∧
      preOutput D M n k 57 = 8*D*M := by
  simp [preOutput,prePlan,initialEnv,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value]

set_option maxHeartbeats 2500000 in
theorem scheduled_values (D M n k : ℕ) (m : Mem)
    (out : ∀ j : Fin 112, m.index j = scheduleOutput D M n k j) :
    ScheduleAt D M n k m ∧ Offsets D n m := by
  let lim := V5EllipsoidNativeSearch.limit D M
  let grid := V5EllipsoidSqrtBounds.gridExponent D lim
  let root := V5EllipsoidSqrtBounds.rootExponent D M
  let scalar := V5EllipsoidSqrtBounds.scalarBudget D M
  let matrix := V5EllipsoidStepRAM.matrixHeight D M
  let raw := V5EllipsoidMatrix.rawHeight D matrix
  let bracket := V5EllipsoidStepRAM.bracketExp D M
  let x := preOutput D M n k
  let z := maxOutput (quotaOutput D M n k)
  have zkeep (i : Fin 112) (h64 : i ≠ 64) (h98 : i ≠ 98) : z i = x i := by
    simp [z,maxOutput,quotaOutput,h64,h98,x]
  have h0 : z 0 = D := (zkeep 0 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value])
  have h1 : z 1 = M := (zkeep 1 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value])
  have h2 : z 2 = k := (zkeep 2 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value])
  have h3 : z 3 = (layout D).A := (zkeep 3 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,layout])
  have h4 : z 4 = (layout D).a := (zkeep 4 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,layout])
  have h5 : z 5 = (layout D).u := (zkeep 5 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,layout])
  have h6 : z 6 = (layout D).c := (zkeep 6 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,layout])
  have h7 : z 7 = (layout D).C := (zkeep 7 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,layout])
  have h8 : z 8 = (layout D).S := (zkeep 8 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,layout])
  have h40 : z 40 = root := (zkeep 40 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,root,V5EllipsoidSqrtBounds.rootExponent,V5EllipsoidSqrtBounds.formHeight,V5EllipsoidSqrtBounds.stateWidth,V5EllipsoidSqrtBounds.gridExponent,lim,V5EllipsoidNativeSearch.limit,V5EllipsoidSqrtBounds.stepLimit,V5EllipsoidSqrtBounds.budgetExponent])
  have h41 : z 41 = V5EllipsoidSqrtBounds.gridExponent D k := (zkeep 41 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,V5EllipsoidSqrtBounds.gridExponent])
  have h42 : z 42 = D*D := (zkeep 42 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value])
  have h44 : z 44 = V5EllipsoidStepRAM.accuracyExp D := (zkeep 44 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,V5EllipsoidStepRAM.accuracyExp])
  have h52 : z 52 = lim := (zkeep 52 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,lim,V5EllipsoidNativeSearch.limit,V5EllipsoidSqrtBounds.stepLimit,V5EllipsoidSqrtBounds.budgetExponent])
  have h53 : z 53 = grid := (zkeep 53 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,grid,V5EllipsoidSqrtBounds.gridExponent,lim,V5EllipsoidNativeSearch.limit,V5EllipsoidSqrtBounds.stepLimit,V5EllipsoidSqrtBounds.budgetExponent])
  have h76 : z 76 = n := (zkeep 76 (by decide) (by decide)).trans (by simp [x,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value])
  have h64 : z 64 = scalar := by
    simp [z,maxOutput,quotaOutput,preOutput,prePlan,HeaderPlan.output,initialEnv,reg,AddressTerm.value,AddressOp.value,scalar,V5EllipsoidSqrtBounds.scalarBudget,V5EllipsoidSqrt.width,V5EllipsoidSqrtBounds.rootExponent,V5EllipsoidSqrtBounds.formHeight,V5EllipsoidSqrtBounds.stateWidth,V5EllipsoidSqrtBounds.gridExponent,lim,V5EllipsoidNativeSearch.limit,V5EllipsoidSqrtBounds.stepLimit,V5EllipsoidSqrtBounds.budgetExponent]
  have h98 : z 98 = V5SignSearch.bitBudget D M := by simp [z,maxOutput,quotaOutput]
  have atOut (i : Fin 112) : m.index i = postPlan.output z i := out i
  have t0 : m.index 0 = D := (atOut 0).trans (by simpa [postPlan,HeaderPlan.output] using h0)
  have t1 : m.index 1 = M := (atOut 1).trans (by simpa [postPlan,HeaderPlan.output] using h1)
  have t2 : m.index 2 = k := (atOut 2).trans (by simpa [postPlan,HeaderPlan.output] using h2)
  have t3 : m.index 3 = (layout D).A := (atOut 3).trans (by simpa [postPlan,HeaderPlan.output] using h3)
  have t4 : m.index 4 = (layout D).a := (atOut 4).trans (by simpa [postPlan,HeaderPlan.output] using h4)
  have t5 : m.index 5 = (layout D).u := (atOut 5).trans (by simpa [postPlan,HeaderPlan.output] using h5)
  have t6 : m.index 6 = (layout D).c := (atOut 6).trans (by simpa [postPlan,HeaderPlan.output] using h6)
  have t7 : m.index 7 = (layout D).C := (atOut 7).trans (by simpa [postPlan,HeaderPlan.output] using h7)
  have t8 : m.index 8 = (layout D).S := (atOut 8).trans (by simpa [postPlan,HeaderPlan.output] using h8)
  have t40 : m.index 40 = root := (atOut 40).trans (by simpa [postPlan,HeaderPlan.output] using h40)
  have t41 : m.index 41 = V5EllipsoidSqrtBounds.gridExponent D k := (atOut 41).trans (by simpa [postPlan,HeaderPlan.output] using h41)
  have t42 : m.index 42 = D*D := (atOut 42).trans (by simpa [postPlan,HeaderPlan.output] using h42)
  have t44 : m.index 44 = V5EllipsoidStepRAM.accuracyExp D := (atOut 44).trans (by simpa [postPlan,HeaderPlan.output] using h44)
  have t52 : m.index 52 = lim := (atOut 52).trans (by simpa [postPlan,HeaderPlan.output] using h52)
  have t76 : m.index 76 = n := (atOut 76).trans (by simpa [postPlan,HeaderPlan.output] using h76)
  have z43 : 2*(D*(2*matrix+1))+3*matrix+1+grid+1=bracket := rfl
  have z65 : 64*(scalar+V5EllipsoidStepRAM.accuracyExp D+D+grid+1)=matrix := rfl
  have h43 : m.index 43 = bracket := (atOut 43).trans (by
    simp [postPlan,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value,h0,h44,h53,h64,z65,z43])
  have h67 : m.index 67 = V5EllipsoidNativeSearch.widthCap D M := (atOut 67).trans (by
    simp [postPlan,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value,h0,h44,h53,h64,z65,z43] <;> rfl)
  have h68 : m.index 68 = V5EllipsoidNativeSearch.stepCap D M := (atOut 68).trans (by
    simp [postPlan,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value,h0,h40,h42,h44,h53,h64,z65,z43] <;> rfl)
  have h69 : m.index 69 = base D M n k := (atOut 69).trans (by
    simp [postPlan,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value,h0,h1,h2,h8,h40,h41,h42,h44,h53,h64,h76,z65,z43] <;> rfl)
  have h71 : m.index 71 = cap D M n k := (atOut 71).trans (by
    simp [postPlan,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value,h0,h1,h2,h8,h40,h41,h42,h44,h53,h64,h76,z65,z43] <;> rfl)
  have h85 : m.index 85 = V5EllipsoidNativeSearch.horizon D M := (atOut 85).trans (by
    simp [postPlan,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value,h0,h98] <;> rfl)
  have fst : ScheduleAt D M n k m := by
    refine ⟨⟨t0,t3,t4,t5,t6,t7,t8,t40,t41,t42,h43,t44⟩,h85,t76,h69,h71,h68,h67,t52,?_⟩
    intro i hi
    by_cases low : i < 9
    · interval_cases i <;> simp only [t0,t1,t2,t3,t4,t5,t6,t7,t8] <;> unfold base layout <;> dsimp <;> omega
    by_cases high : 40 ≤ i
    · interval_cases i <;> simp only [t40,t41,t42,h43,t44] <;> unfold base <;> omega
    let j : Fin 112 := ⟨i,by omega⟩
    have ne (a : Fin 112) (h : a.val < 9 ∨ 40 ≤ a.val) : j ≠ a := by
      intro eq
      have e := congrArg Fin.val eq
      change i = a.val at e
      omega
    have o0 : j ≠ 0 := ne 0 (by decide)
    have o1 : j ≠ 1 := ne 1 (by decide)
    have o2 : j ≠ 2 := ne 2 (by decide)
    have o76 : j ≠ 76 := ne 76 (by decide)
    have result : scheduleOutput D M n k j=0 := by
      simp only [scheduleOutput,postPlan,maxOutput,quotaOutput,preOutput,prePlan,HeaderPlan.output,
        Function.update_of_ne (ne 42 (by decide)), Function.update_of_ne (ne 3 (by decide)), Function.update_of_ne (ne 4 (by decide)),
        Function.update_of_ne (ne 5 (by decide)), Function.update_of_ne (ne 6 (by decide)), Function.update_of_ne (ne 7 (by decide)),
        Function.update_of_ne (ne 8 (by decide)), Function.update_of_ne (ne 44 (by decide)), Function.update_of_ne (ne 41 (by decide)),
        Function.update_of_ne (ne 50 (by decide)), Function.update_of_ne (ne 51 (by decide)), Function.update_of_ne (ne 52 (by decide)),
        Function.update_of_ne (ne 53 (by decide)), Function.update_of_ne (ne 54 (by decide)), Function.update_of_ne (ne 55 (by decide)),
        Function.update_of_ne (ne 40 (by decide)), Function.update_of_ne (ne 56 (by decide)), Function.update_of_ne (ne 57 (by decide)),
        Function.update_of_ne (ne 60 (by decide)), Function.update_of_ne (ne 61 (by decide)), Function.update_of_ne (ne 62 (by decide)),
        Function.update_of_ne (ne 63 (by decide)), Function.update_of_ne (ne 98 (by decide)), Function.update_of_ne (ne 64 (by decide)),
        Function.update_of_ne (ne 65 (by decide)), Function.update_of_ne (ne 66 (by decide)), Function.update_of_ne (ne 43 (by decide)),
        Function.update_of_ne (ne 67 (by decide)), Function.update_of_ne (ne 68 (by decide)), Function.update_of_ne (ne 69 (by decide)),
        Function.update_of_ne (ne 71 (by decide)), Function.update_of_ne (ne 85 (by decide)), Function.update_of_ne (ne 73 (by decide)),
        Function.update_of_ne (ne 74 (by decide)), Function.update_of_ne (ne 75 (by decide)), Function.update_of_ne (ne 77 (by decide)),
        Function.update_of_ne (ne 79 (by decide)), Function.update_of_ne (ne 81 (by decide)), Function.update_of_ne (ne 83 (by decide)),
        Function.update_of_ne (ne 84 (by decide)),
        initialEnv,o0,o1,o2,o76,if_false]
    exact ((out j).trans result).le.trans (Nat.zero_le _)
  refine ⟨fst,?_⟩
  refine ⟨(atOut 73).trans ?_,(atOut 74).trans ?_,(atOut 75).trans ?_,(atOut 77).trans ?_,
    (atOut 79).trans ?_,(atOut 81).trans ?_,(atOut 83).trans ?_,(atOut 84).trans ?_⟩ <;>
    simp [postPlan,HeaderPlan.output,reg,AddressTerm.value,AddressOp.value,h0,h76] <;> ring

theorem schedule_correct (D M n k F p W : ℕ) (m : Mem) (dim : 2 ≤ D) (nonempty : 1 ≤ M)
    (entry : Inputs D M n k F p m) (safe : Safe W m) (wide : quotaWidth D M ≤ W) :
    ∃ t, (Fragment.ofBlock scheduleBlock).Run (fun q : ℚ => ratBits q ≤ W) m (scheduleClock (D+M+n+k)) t ∧
      ScheduleAt D M n k t ∧ Offsets D n t ∧
      (∀ j, 102 ≤ j → j ≤ 109 → t.data j = 0) ∧
      (∀ j, j < 102 ∨ 109 < j → t.data j = m.data j) ∧
      (∀ j, 232 ≤ j → t.index j = m.index j) := by
  let P := fun q : ℚ => ratBits q ≤ W
  let total := D+M+n+k
  let a := initialMemory m
  have init : Block.Eval (Safe W) (Boot.program initialOps) m 116 a := Boot.ops_spec P initialOps m safe
  obtain ⟨iLo,iHi⟩ := initial_read D M n k F p m entry
  obtain ⟨b,preTicks,preRun,preCost,preData,preIndex⟩ :=
    HeaderPlan.correct (P := P) prePlan 192 (by decide) a (initialEnv D M n k) iLo init.safe_end
  obtain ⟨p50,p56,p57⟩ := pre_quota_inputs D M n k
  obtain ⟨c,quotaRun,quota98,quotaIndex,quotaFrame,quotaZero⟩ := exact_quota D M W b dim nonempty
    preRun.safe_end wide ((preIndex 50).trans p50) ((preIndex 56).trans p56) ((preIndex 57).trans p57)
  let d := c.putIndex 64 (max (c.index 60) (max (c.index 61) (max (c.index 62) (c.index 63))))
  obtain ⟨maxTicks,hMax,maxRun⟩ := maxima_correct W c quotaRun.safe_end
  have cr (i : Fin 112) : c.index i = quotaOutput D M n k i := by
    by_cases h : i=98
    · subst i; simpa [quotaOutput] using quota98
    · have e98 : i.val ≠ 98 := fun eq => h (Fin.ext eq)
      have e172 : i.val ≠ 172 := by have := i.isLt; omega
      exact (quotaIndex i.val e98 e172).trans (by simpa [quotaOutput,h,preOutput] using preIndex i)
  let penv := maxOutput (quotaOutput D M n k)
  have get (i : Fin 112) : d.index i = penv i := by
    by_cases h : i=64
    · subst i
      have e60 : c.index 60 = quotaOutput D M n k 60 := cr 60
      have e61 : c.index 61 = quotaOutput D M n k 61 := cr 61
      have e62 : c.index 62 = quotaOutput D M n k 62 := cr 62
      have e63 : c.index 63 = quotaOutput D M n k 63 := cr 63
      simp [d,penv,maxOutput,e60,e61,e62,e63]
    · have e64 : i.val ≠ 64 := fun eq => h (Fin.ext eq)
      simpa [d,penv,maxOutput,h,e64] using cr i
  obtain ⟨t,postTicks,postRun,postCost,postData,postIndex⟩ :=
    HeaderPlan.correct (P := P) postPlan 192 (by decide) d penv get maxRun.safe_end
  obtain ⟨atSchedule,off⟩ := scheduled_values D M n k t postIndex
  have iBound (i : Fin 112) : initialEnv D M n k i ≤ total+1 := by
    unfold initialEnv total
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  have size₁ := HeaderPlan.cost_le prePlan (initialEnv D M n k) (total+1) iBound
  have ab₁ := endBudget_correct prePlan (initialEnv D M n k) (total+1) iBound
  have quotaLe : polynomialQuota.eval (D+M) ≤ polynomialQuota.eval total := by
    simp only [polynomialQuota, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [total]; omega) _)
  have bitsSmall : V5SignSearch.bitBudget D M ≤ polynomialQuota.eval total := by
    have qC := quota_clock D M
    exact (show V5SignSearch.bitBudget D M ≤ polynomialQuota.eval (D+M) by omega).trans quotaLe
  have planValue : planEnd.eval total = (endBudget prePlan).eval (total+1) + polynomialQuota.eval total := by
    simp [planEnd,Polynomial.eval_comp]
  have cBound (i : Fin 112) : quotaOutput D M n k i ≤ planEnd.eval total := by
    rw [planValue]
    by_cases h : i=98
    · subst i; simpa [quotaOutput] using bitsSmall.trans (Nat.le_add_left _ _)
    · simpa [quotaOutput,h,preOutput] using (ab₁ i).trans (Nat.le_add_right _ _)
  have pBound (i : Fin 112) : penv i ≤ planEnd.eval total := by
    by_cases h : i=64
    · subst i
      simpa [penv,maxOutput] using max_le (cBound 60) (max_le (cBound 61) (max_le (cBound 62) (cBound 63)))
    · simpa [penv,maxOutput,h] using cBound i
  have size₂ := HeaderPlan.cost_le postPlan penv (planEnd.eval total) pBound
  have run := (Fragment.Run.ofBlock init).seq <| (Fragment.Run.ofBlock preRun).seq <|
    quotaRun.seq <| (Fragment.Run.ofBlock maxRun).seq (Fragment.Run.ofBlock postRun)
  have tData : t.data=c.data := postData
  have allFrame (j : ℕ) (hj : 232 ≤ j) : t.index j = m.index j := by
    have hpre := preRun.index_frame (R := 232) (by decide) hj
    have hpost := postRun.index_frame (R := 232) (by decide) hj
    have hq := quotaIndex j (by omega) (by omega)
    have hmax : d.index j = c.index j := Memory.putIndex_ne _ (by omega) _
    exact hpost.trans (hmax.trans (hq.trans (hpre.trans (iHi j hj))))
  refine ⟨t,?_,atSchedule,off,fun j lo hi => (congrFun tData j).trans (quotaZero j lo hi),?_,allFrame⟩
  · apply run.mono
    change 116+(preTicks+(polynomialQuota.eval (D+M)+(maxTicks+postTicks))) ≤
      125+prePlan.budget.eval (total+1)+polynomialQuota.eval total+postPlan.budget.eval (planEnd.eval total)
    omega
  · intro j hj
    exact (congrFun tData j).trans ((quotaFrame j hj).trans (congrFun (preData.trans (Boot.ops_data initialOps m)) j))

set_option maxHeartbeats 4000000 in
theorem descriptor_correct (D M n k F p W : ℕ) (m : Mem) (entry : Inputs D M n k F p m)
    (setup : ScheduleAt D M n k m) (offs : Offsets D n m) (separate : cap D M n k < F) (safe : Safe W m) :
    ∃ t, (Fragment.ofBlock descriptorBlock).Run (fun q : ℚ => ratBits q ≤ W) m
      (4096*(D+M+n+k+1)^3) t ∧ Descriptors D n F p t ∧
      (∀ i, i ≠ 138 → i ≠ 139 → t.data i=m.data i) ∧ t.data 138=0 ∧ t.data 139=0 ∧
      (∀ i < 138, i ≠ 80 → i ≠ 82 → t.index i=m.index i) ∧
      (∀ i, ¬ indexWritten D n F i → t.index i=m.index i) := by
  let A := (layout D).a
  let C := (layout D).c
  let dl := dir F D n false
  let dr := dir F D n true
  let hl := hdr F D n false 0
  let hr := hdr F D n true 0
  let pl := head F D n false 0
  let pr := head F D n true 0
  have realA : 1024 ≤ A := by simp [A,layout,matrixOrigin]
  have highA : 232 ≤ A := by omega
  have roomA : A+D ≤ F := by
    unfold cap base layout at separate
    dsimp [A,layout] at separate ⊢
    omega
  have geom : F+2*D=dl ∧ dl+n=dr ∧ dr+n=hl ∧ hl+2*n=hr ∧ hr+2*n=pl ∧
      pl+n*(n+1)=pr ∧ pr+n*(n+1)=endAddr F D n := by
    simp [dl,dr,hl,hr,pl,pr,dir,hdr,head,endAddr]
    repeat' constructor
    all_goals ring
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩ := geom
  have dst (x : ℕ × ℕ) (hx : x ∈ moves) : (x.1 = 82 ∨ 140 ≤ x.1) ∧ x.1 < 232 ∧ x.1 ≠ 173 := by
    have h : x.1 ∈ moves.map Prod.fst := List.mem_map.mpr ⟨x,hx,rfl⟩
    simp [moves] at h
    omega
  have src (x : ℕ × ℕ) (hx : x ∈ moves) : x.2 ≤ 84 ∧ x.2 ≠ 82 := by
    have h : x.2 ∈ moves.map Prod.snd := List.mem_map.mpr ⟨x,hx,rfl⟩
    simp [moves] at h
    omega
  have well : MovesSafe moves :=
    ⟨by decide,fun x hx => ⟨(dst x hx).2.2,by have := (dst x hx).2.1; omega,by have := (src x hx).1; omega⟩,
      fun x hx y hy => by have := dst x hx; have := src y hy; omega⟩
  obtain ⟨r,relRun,rData,rValue,rFrame⟩ := relocate_correct moves W m safe well
  have own (i : ℕ) (hi : i < 138) (e : i ≠ 82) : r.index i = m.index i := by
    apply rFrame i (by omega)
    simp only [moves,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.fst]
    omega
  have mh := setup.step
  have ra : r.index 4 = A := (own 4 (by decide) (by decide)).trans mh.2.2.1
  have rc : r.index 6 = C := (own 6 (by decide) (by decide)).trans mh.2.2.2.2.1
  have r0 : r.index 0 = D := (own 0 (by decide) (by decide)).trans mh.1
  have r76 : r.index 76 = n := (own 76 (by decide) (by decide)).trans setup.agents
  have r84 : r.index 84 = n+1 := (own 84 (by decide) (by decide)).trans offs.step
  have r236 : r.index 236 = F := (rFrame 236 (by decide) (by decide)).trans entry.2.2.2.2.1
  have r237 : r.index 237 = p := (rFrame 237 (by decide) (by decide)).trans entry.2.2.2.2.2
  have r140 : r.index 140 = outputBase F D := by
    simpa [mh.1,entry.2.2.2.2.1,outputBase,Nat.add_assoc] using rValue (140,0) (by decide)
  have r141 : r.index 141 = primitive F D := by
    simpa [mh.1,entry.2.2.2.2.1,primitive,Nat.add_assoc] using rValue (141,0) (by decide)
  have r142 : r.index 142 = dl := by
    simpa [offs.prim,entry.2.2.2.2.1,dl,dir,Nat.add_assoc] using rValue (142,73) (by decide)
  have r143 : r.index 143 = dr := by
    simpa [offs.right,entry.2.2.2.2.1,dr,dir,Nat.add_assoc] using rValue (143,74) (by decide)
  have r144 : r.index 144 = hl := by
    simpa [offs.leftHeader,entry.2.2.2.2.1,hl,hdr,Nat.add_assoc] using rValue (144,75) (by decide)
  have r145 : r.index 145 = hr := by
    have v : r.index 145 = m.index 236 + m.index 77 := rValue (145,77) (by decide)
    rw [entry.2.2.2.2.1,offs.rightHeader] at v
    exact v.trans (by simp [hr,hdr]; ring)
  have r146 : r.index 146 = pl := by
    simpa [offs.leftHead,entry.2.2.2.2.1,pl,head,Nat.add_assoc] using rValue (146,79) (by decide)
  have r147 : r.index 147 = pr := by
    simpa [offs.rightHead,entry.2.2.2.2.1,pr,head,Nat.add_assoc] using rValue (147,81) (by decide)
  have r82 : r.index 82 = F+D+n := by
    simpa [offs.costs,entry.2.2.2.2.1,Nat.add_assoc] using rValue (82,83) (by decide)
  have r221 : r.index 221 = F+2*D := by
    simpa [offs.prim,entry.2.2.2.2.1,Nat.add_assoc] using rValue (221,73) (by decide)
  have r222 : r.index 222 = dl+n := by
    simpa [offs.right,entry.2.2.2.2.1,dl,dir,Nat.add_assoc] using rValue (222,74) (by decide)
  have r227 : r.index 227 = dr+n := by
    have v : r.index 227 = m.index 236 + m.index 75 := rValue (227,75) (by decide)
    rw [entry.2.2.2.2.1,offs.leftHeader] at v
    exact v.trans (by simp [dr,dir]; ring)
  obtain ⟨b,primRun,bData,bMap,bFrame⟩ := primitive_correct D F A C W r relRun.safe_end r0 r236 r141 ra rc highA roomA
  have bLow (i : ℕ) (hi : i < 156) : b.index i = r.index i := bFrame i (.inl hi) (by omega) (by omega)
  obtain ⟨l,lRun,lData,lPaths,lFrame⟩ := path_correct 142 144 146 n dl hl pl W b primRun.safe_end
    (by decide) (by decide) (by decide) ((bLow 76 (by decide)).trans r76) ((bLow 84 (by decide)).trans r84)
    ((bLow 142 (by decide)).trans r142) ((bLow 144 (by decide)).trans r144) ((bLow 146 (by decide)).trans r146)
    (by omega) (by omega)
  have lLow (i : ℕ) (hi : i < 156) : l.index i = r.index i :=
    (lFrame i (.inl (by omega)) (by omega) (by omega)).trans (bLow i hi)
  obtain ⟨h,hRun,hData,hPaths,hFrame⟩ := path_correct 143 145 147 n dr hr pr W l lRun.safe_end
    (by decide) (by decide) (by decide) ((lLow 76 (by decide)).trans r76) ((lLow 84 (by decide)).trans r84)
    ((lLow 143 (by decide)).trans r143) ((lLow 145 (by decide)).trans r145) ((lLow 147 (by decide)).trans r147)
    (by omega) (by omega)
  have hLow (i : ℕ) (hi : i < 156) : h.index i = r.index i :=
    (hFrame i (.inl (by omega)) (by omega) (by omega)).trans (lLow i hi)
  have hTop (i : ℕ) (lo : 178 < i) (hi : i < 232) : h.index i = r.index i :=
    (hFrame i (.inr lo) (by omega) (by omega)).trans ((lFrame i (.inr lo) (by omega) (by omega)).trans
      (bFrame i (.inr (by omega)) (by omega) (by omega)))
  have pValue : h.index 237=p :=
    (hFrame 237 (.inr (by decide)) (by omega) (by omega)).trans ((lFrame 237 (.inr (by decide)) (by omega) (by omega)).trans
      ((bFrame 237 (.inr (by decide)) (by omega) (by omega)).trans r237))
  let s := h.putIndex 80 (h.index 237)
  have precRun : Block.Eval (Safe W) (.op (.addrCopy 80 237)) h 1 s :=
    op_addrCopy h 80 237 hRun.safe_end hRun.safe_end
  have zeroSmall : 3 ≤ W := by
    have q := safe 138
    unfold ratBits at q
    omega
  obtain ⟨t,tRun,tIdx,tData⟩ := zero_list [138,139] W s precRun.safe_end zeroSmall
  have ti (i : ℕ) (hi : i ≠ 80) : t.index i = h.index i :=
    (congrFun tIdx i).trans (Memory.putIndex_ne h hi _)
  have tπ : t.index 80=p := (congrFun tIdx 80).trans (by simp [s,pValue])
  have dict (side : Bool) (i : ℕ) (hi : i<n) : t.index (dir F D n side+i)=hdr F D n side i ∧
      t.index (hdr F D n side i)=head F D n side i ∧ t.index (hdr F D n side i+1)=0 := by
    cases side
    · obtain ⟨a,b,c⟩ := lPaths i hi
      have key (j : ℕ) (range : (dl ≤ j ∧ j < dl+n) ∨ (hl ≤ j ∧ j < hl+2*n)) : t.index j = l.index j :=
        (ti j (by omega)).trans (hFrame j (.inr (by omega)) (by omega) (by omega))
      have hd : hdr F D n false i = hl+2*i := by simp [hl,hdr]
      have hp : head F D n false i = pl+(n+1)*i := by simp [pl,head]
      rw [hd,hp]
      exact ⟨(key _ (by exact .inl ⟨by omega,by omega⟩)).trans a,
        (key _ (by exact .inr ⟨by omega,by omega⟩)).trans b,
        (key _ (by exact .inr ⟨by omega,by omega⟩)).trans c⟩
    · obtain ⟨a,b,c⟩ := hPaths i hi
      have hd : hdr F D n true i = hr+2*i := by simp [hr,hdr]
      have hp : head F D n true i = pr+(n+1)*i := by simp [pr,head]
      rw [hd,hp]
      exact ⟨(ti _ (by change dr+i ≠ 80; omega)).trans a,
        (ti _ (by omega)).trans b,(ti _ (by omega)).trans c⟩
  have keepMap (j : ℕ) (hs : (A≤j ∧ j<A+D) ∨ (F≤j ∧ j<F+2*D)) : t.index j = b.index j :=
    (ti j (by omega)).trans ((hFrame j (.inr (by omega)) (by omega) (by omega)).trans
      (lFrame j (.inr (by omega)) (by omega) (by omega)))
  have result : Descriptors D n F p t := by
    refine ⟨tπ,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (ti 82 (by decide)).trans ((hLow 82 (by decide)).trans r82)
    · exact (ti 140 (by decide)).trans ((hLow 140 (by decide)).trans r140)
    · exact (ti 141 (by decide)).trans ((hLow 141 (by decide)).trans r141)
    · exact (ti 142 (by decide)).trans ((hLow 142 (by decide)).trans r142)
    · exact (ti 143 (by decide)).trans ((hLow 143 (by decide)).trans r143)
    · exact (ti 144 (by decide)).trans ((hLow 144 (by decide)).trans r144)
    · exact (ti 145 (by decide)).trans ((hLow 145 (by decide)).trans r145)
    · exact (ti 146 (by decide)).trans ((hLow 146 (by decide)).trans r146)
    · exact (ti 147 (by decide)).trans ((hLow 147 (by decide)).trans r147)
    · exact (ti 221 (by decide)).trans ((hTop 221 (by decide) (by decide)).trans r221)
    · exact (ti 222 (by decide)).trans ((hTop 222 (by decide) (by decide)).trans r222)
    · exact (ti 227 (by decide)).trans ((hTop 227 (by decide) (by decide)).trans r227)
    · intro i hi
      exact (keepMap _ (.inr (by simp [primitive]; omega))).trans (bMap i hi).1
    · intro i hi
      exact (keepMap _ (.inr (by simp [factor]; omega))).trans (bMap i hi).2.1
    · intro i hi
      exact (keepMap _ (.inl (by change A ≤ A+i ∧ A+i < A+D; omega))).trans (bMap i hi).2.2
    · exact fun side i hi => (dict side i hi).1
    · exact fun side i hi => (dict side i hi).2.1
    · exact fun side i hi => (dict side i hi).2.2
  have full : (Fragment.ofBlock descriptorBlock).Run (fun q : ℚ => ratBits q ≤ W) m
      (relocateCost moves m + (10*D+6 + (pathCost n + (pathCost n + (1+2))))) t :=
    Fragment.Run.ofBlock (relRun.seq (primRun.seq (lRun.seq (hRun.seq (precRun.seq tRun)))))
  let x := D+M+n+k+1
  have hD : D ≤ x := by dsimp [x]; omega
  have hx : 1 ≤ x := by simp [x]
  have hn : n+1 ≤ x := by dsimp [x]; omega
  have qr : n*(n+1) ≤ x*x := Nat.mul_le_mul (by omega) hn
  have sq : x*x ≤ x^3 := by rw [show x^3=x*x*x by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
  have cube : x ≤ x^3 := (Nat.le_mul_of_pos_right _ (by omega)).trans sq
  have rBound : relocateCost moves m ≤ 300*x+20*(x*x)+36 := by
    simp [relocateCost,moves,mh.1,offs.prim,offs.right,offs.leftHeader,offs.rightHeader,offs.leftHead,
      offs.rightHead,offs.costs]
    omega
  have pBound : pathCost n ≤ 6+12*x+4*(x*x) := by
    unfold pathCost
    rw [Nat.mul_add,show n * (4 * (n + 1)) = 4*(n*(n+1)) by ring]
    omega
  have hd : h.data = m.data := hData.trans (lData.trans (bData.trans rData))
  refine ⟨t,full.mono ?_,result,?_,?_,?_,?_,?_⟩
  · change relocateCost moves m + (10*D+6 + (pathCost n + (pathCost n + (1+2)))) ≤ 4096*x^3
    omega
  · intro i h138 h139
    have out : i ∉ ([138,139] : List ℕ) := by simp [h138,h139]
    exact (by simpa [out,s] using (tData i).trans (show (if i ∈ ([138,139] : List ℕ) then 0 else s.data i)=m.data i by
      simpa [out,s] using congrFun hd i))
  · simpa using tData 138
  · simpa using tData 139
  · intro i hi e80 e82
    exact (ti i e80).trans ((hLow i (by omega)).trans (own i hi e82))
  · intro i hi
    have h0 : 232 ≤ i := by
      by_contra no
      exact hi (Or.inl (by omega))
    have h1 : i < A ∨ A+D ≤ i := by
      by_contra no
      exact hi (Or.inr (Or.inl (by change A ≤ i ∧ i < A + D; omega)))
    have h2 : i < F ∨ endAddr F D n ≤ i := by
      by_contra no
      exact hi (Or.inr (Or.inr (by omega)))
    have fit : i ∉ moves.map Prod.fst := by
      simp only [moves,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.fst]
      omega
    exact (ti i (by omega)).trans ((hFrame i (.inr (by omega)) (by omega) (by omega)).trans
      ((lFrame i (.inr (by omega)) (by omega) (by omega)).trans
        ((bFrame i (.inr (by omega)) h1 (by omega)).trans (rFrame i (by omega) fit))))


theorem setup_correct (D M n k F p W : ℕ) (m : Mem) (dim : 2 ≤ D) (nonempty : 1 ≤ M)
    (entry : Inputs D M n k F p m) (separate : cap D M n k < F)
    (safe : Safe W m) (wide : quotaWidth D M ≤ W) :
    ∃ t, fragment.Run (fun q : ℚ => ratBits q ≤ W) m (timePolynomial.eval (D+M+n+k)) t ∧
      ScheduleAt D M n k t ∧ Descriptors D n F p t ∧
      (∀ i, ¬scalarWritten i → t.data i=m.data i) ∧
      (∀ i, scalarWritten i → t.data i=0) ∧
      (∀ i, ¬indexWritten D n F i → t.index i=m.index i) := by
  obtain ⟨s,sRun,schedule,offset,zeros,passed,ix⟩ :=
    schedule_correct D M n k F p W m dim nonempty entry safe wide
  have enter : Inputs D M n k F p s := by
    simpa only [Inputs, ix 232 (by decide),ix 233 (by decide),ix 234 (by decide),ix 235 (by decide),
      ix 236 (by decide),ix 237 (by decide)] using entry
  obtain ⟨t,tRun,description,tFrame,e138,e139,tLow,tHigh⟩ :=
    descriptor_correct D M n k F p W s enter schedule offset separate sRun.safe_end
  have atStep : V5EllipsoidStepRAM.Addresses D M k (layout D) t := by
    simpa only [V5EllipsoidStepRAM.Addresses,tLow 0 (by decide) (by decide) (by decide),
      tLow 3 (by decide) (by decide) (by decide),tLow 4 (by decide) (by decide) (by decide),
      tLow 5 (by decide) (by decide) (by decide),tLow 6 (by decide) (by decide) (by decide),
      tLow 7 (by decide) (by decide) (by decide),tLow 8 (by decide) (by decide) (by decide),
      tLow 40 (by decide) (by decide) (by decide),tLow 41 (by decide) (by decide) (by decide),
      tLow 42 (by decide) (by decide) (by decide),tLow 43 (by decide) (by decide) (by decide),
      tLow 44 (by decide) (by decide) (by decide)] using schedule.step
  have atSchedule : ScheduleAt D M n k t :=
    ⟨atStep,(tLow 85 (by decide) (by decide) (by decide)).trans schedule.quota,
      (tLow 76 (by decide) (by decide) (by decide)).trans schedule.agents,
      (tLow 69 (by decide) (by decide) (by decide)).trans schedule.baseReg,
      (tLow 71 (by decide) (by decide) (by decide)).trans schedule.capReg,
      (tLow 68 (by decide) (by decide) (by decide)).trans schedule.stepClock,
      (tLow 67 (by decide) (by decide) (by decide)).trans schedule.stepWidth,
      (tLow 52 (by decide) (by decide) (by decide)).trans schedule.limitReg,
      fun j hj => (tLow j (by omega) (by omega) (by omega)).le.trans (schedule.low j hj)⟩
  refine ⟨t,?_,atSchedule,description,?_,?_,?_⟩
  · apply (sRun.seq tRun).mono
    simp only [scheduleClock,timePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_one]
    omega
  · intro j hj
    unfold scalarWritten at hj
    exact (tFrame j (by omega) (by omega)).trans (passed j (by omega))
  · intro j hj
    rcases hj with ⟨hLo,hHi⟩ | hj | hj
    · exact (tFrame j (by omega) (by omega)).trans (zeros j hLo hHi)
    · simpa only [hj] using e138
    · simpa only [hj] using e139
  · intro i hi
    exact (tHigh i hi).trans (ix i (by
      by_contra no
      exact hi (Or.inl (by omega))))


end EF1FPO.V5NativeSearchSetup
