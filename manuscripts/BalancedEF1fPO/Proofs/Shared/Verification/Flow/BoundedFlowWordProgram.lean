import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowLayout
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowWordCalls

/-! Common bit-polynomial table emitter for both phases, with addressable scalar network data. -/
set_option autoImplicit false
namespace FairDivision.FE.BoundedFlowWordProgram
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open Lax109476.RationalEncoding BoundedFlowProgram BoundedFlowLayout
abbrev W := List Bool
structure Fields where
  n : W → ℕ
  k : W → ℕ
  inc : W → ℕ → ℕ → W
  cap : W → ℕ → W
  sup : W → ℕ → W
  pri : W → ℕ → W
  sec : W → ℕ → W
def One (f : W → ℕ → W) := ∀ {z : W → W} {j : W → ℕ}, z∈FP → UnaryFn j → (fun u => f (z u) (j u))∈FP
structure Polynomial (R : Fields) : Prop where
  hn : UnaryFn R.n
  hk : UnaryFn R.k
  inc : ∀ {z : W→W} {i j : W→ℕ}, z∈FP → UnaryFn i → UnaryFn j → (fun u => R.inc (z u) (i u) (j u))∈FP
  cap : One R.cap
  sup : One R.sup
  pri : One R.pri
  sec : One R.sec
def fill {k : ℕ} (f : Fin k → ℚ) (i : ℕ) := if h:i<k then f ⟨i,h⟩ else 0
structure Spells {n k : ℕ} (R : Fields) (z : W) (D : Data n k) : Prop where
  hn : R.n z=n
  hk : R.k z=k
  inc : ∀ i j,R.inc z i j=rat (fill (fun u => fill (directedIncidenceRat D.tail D.head u) j) i)
  cap : ∀ i,R.cap z i=rat (fill (fun e => (D.cap e:ℚ)) i)
  sup : ∀ i,R.sup z i=rat (fill (fun u => (D.supply u:ℚ)) i)
  pri : ∀ i,R.pri z i=rat (fill D.primary i)
  sec : ∀ i,R.sec z i=rat (fill D.secondary i)
def idx (z : W) := (pairSnd z).length
def src1 (z : W) := pairFst (pairFst z)
def src2 (z : W) := src1 (pairFst z)
noncomputable def neg (z : W) := run .sub (rat 0) z
noncomputable def mat (R : Fields) (fixed : Bool) (z : W) :=
  let q:=src2 z
  let i:=idx (pairFst z)
  let j:=idx z
  matrix rat neg fixed (R.n q) (R.k q) i j (R.inc q (line (R.k q) i) j) (R.pri q j)
noncomputable def bound (R : Fields) (fixed : Bool) (z : W) :=
  let q:=src1 z
  let i:=idx z
  right (rat 0) neg fixed (R.n q) (R.k q) i (R.cap q i) (R.sup q (line (R.k q) i)) (pairSnd (pairFst z))
noncomputable def obj (R : Fields) (fixed : Bool) (z : W) :=
  let q:=src1 z
  BoundedFlowLayout.cost rat fixed (R.k q) (idx z) (R.sec q (idx z))
noncomputable def word (R : Fields) (fixed : Bool) :=
  table (fun z => nr (R.n (pairFst z)) (R.k (pairFst z))) (fun z => R.k (pairFst z)+2)
    (mat R fixed) (bound R fixed) (obj R fixed)
private theorem orient_fp {k i : W→ℕ} {a : W→W} (hk : UnaryFn k) (hi : UnaryFn i) (ha : a∈FP) :
    (fun z => orient neg (k z) (i z) (a z))∈FP :=
  (FPPred.eq ((hi.sub hk).mod (UnaryFn.const 2)) (UnaryFn.const 0)).ite_mem_FP ha
    (run_mem_FP .sub (constFn_mem_FP _) ha)
private theorem mat_fp (R : Fields) (pr : Polynomial R) (fixed : Bool) : mat R fixed∈FP := by
  have one : src1∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have root : src2∈FP := mem_FP_comp (g:=src1) Cobham.fstBlock_mem_FP one
  have hn:=pr.hn.comp root
  have hk:=pr.hk.comp root
  have j : UnaryFn idx:=UnaryFn.index
  have i := j.comp Cobham.fstBlock_mem_FP
  have ln:= (i.sub hk).div (UnaryFn.const 2)
  have c0 := constFn_mem_FP (rat 0)
  have c1 := constFn_mem_FP (rat 1)
  have cm := constFn_mem_FP (rat (-1))
  unfold mat matrix
  dsimp only
  apply (FPPred.lt i hk).ite_mem_FP ((FPPred.eq i j).ite_mem_FP c1 c0)
  apply orient_fp hk i
  apply (FPPred.lt ln hn).ite_mem_FP ((FPPred.lt j hk).ite_mem_FP (pr.inc root ln j) c0)
  apply (FPPred.eq ln hn).ite_mem_FP ((FPPred.lt j hk).ite_mem_FP (pr.pri root j) ((FPPred.eq j hk).ite_mem_FP cm c1))
  cases fixed
  · exact c0
  · exact (FPPred.lt j hk).ite_mem_FP c0 ((FPPred.eq j hk).ite_mem_FP c1 cm)
private theorem bound_fp (R : Fields) (pr : Polynomial R) (fixed : Bool) : bound R fixed∈FP := by
  have root : src1∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hn:=pr.hn.comp root
  have hk:=pr.hk.comp root
  have i : UnaryFn idx:=UnaryFn.index
  have ln:= (i.sub hk).div (UnaryFn.const 2)
  have c0 := constFn_mem_FP (rat 0)
  unfold bound right
  dsimp only
  apply (FPPred.lt i hk).ite_mem_FP (pr.cap root i)
  apply orient_fp hk i
  apply (FPPred.lt ln hn).ite_mem_FP (pr.sup root ln)
  apply (FPPred.eq ln hn).ite_mem_FP c0
  cases fixed
  · exact c0
  · exact mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
private theorem obj_fp (R : Fields) (pr : Polynomial R) (fixed : Bool) : obj R fixed∈FP := by
  have root : src1∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hk:=pr.hk.comp root
  have j : UnaryFn idx:=UnaryFn.index
  cases fixed
  · exact (FPPred.lt j hk).ite_mem_FP (constFn_mem_FP _) ((FPPred.eq j hk).ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _))
  · exact (FPPred.lt j hk).ite_mem_FP (pr.sec root j) (constFn_mem_FP _)
private theorem mat_rat (fixed : Bool) (n k i j : ℕ) (a b : ℚ) :
    matrix rat neg fixed n k i j (rat a) (rat b)=rat (matrix id Neg.neg fixed n k i j a b) := by
  unfold matrix orient
  split_ifs <;> simp [neg,run_rat,Op.eval]
private theorem rhs_rat (fixed : Bool) (n k i : ℕ) (a b c : ℚ) :
    right (rat 0) neg fixed n k i (rat a) (rat b) (rat c)=rat (right 0 Neg.neg fixed n k i a b c) := by
  unfold right orient
  split_ifs <;> simp [neg,run_rat,Op.eval]
private theorem cost_rat (fixed : Bool) (k j : ℕ) (a : ℚ) :
    BoundedFlowLayout.cost rat fixed k j (rat a)=rat (BoundedFlowLayout.cost id fixed k j a) := by
  unfold BoundedFlowLayout.cost
  split_ifs <;> rfl

theorem word_fp (R : Fields) (pr : Polynomial R) (fixed : Bool) : word R fixed∈FP := by
  have hn:=pr.hn.comp Cobham.fstBlock_mem_FP
  have hk:=pr.hk.comp Cobham.fstBlock_mem_FP
  exact table_fp (hk.add ((hn.add (UnaryFn.const 2)).mul (UnaryFn.const 2))) (hk.add (UnaryFn.const 2))
    (mat_fp R pr fixed) (bound_fp R pr fixed) (obj_fp R pr fixed)
theorem word_exact {n k : ℕ} (D : Data n k) (t : Option ℚ) (R : Fields) (z : W) (sp : Spells R z D) :
    word R t.isSome (pair z (rat (t.getD 0)))=block (encodeProgram (program D t)) := by
  let inp:=pair z (rat (t.getD 0))
  apply table_agrees _ _ _ _ _ inp (program D t) (by simp [inp,sp.hn,sp.hk]) (by simp [inp,sp.hk])
  · intro i j
    change mat R t.isSome (child (child inp i.val) j.val)=rat _
    simp only [mat,src2,src1,idx,inp,child,pairFst_pair,pairSnd_pair,List.length_replicate,
      sp.hn,sp.hk,sp.inc,sp.pri,mat_rat]
    apply congrArg rat
    apply matrix_eq D t (fun i j => fill (fun u => fill (directedIncidenceRat D.tail D.head u) j) i) (fill D.primary)
    · intro i j; simp [fill,i.isLt,j.isLt]
    · intro j; simp [fill,j.isLt]
  · intro i
    change bound R t.isSome (child inp i.val)=rat _
    simp only [bound,src1,idx,inp,child,pairFst_pair,pairSnd_pair,List.length_replicate,sp.hn,sp.hk,sp.cap,sp.sup,rhs_rat]
    apply congrArg rat
    apply right_eq D t (fill (fun e => (D.cap e:ℚ))) (fill (fun u => (D.supply u:ℚ)))
    · intro e; simp [fill,e.isLt]
    · intro u; simp [fill,u.isLt]
  · intro j
    change obj R t.isSome (child inp j.val)=rat _
    simp only [obj,src1,idx,inp,child,pairFst_pair,pairSnd_pair,List.length_replicate,sp.hk,sp.sec,cost_rat]
    apply congrArg rat
    apply cost_eq D t (fill D.secondary)
    intro e
    simp [fill,e.isLt]
end FairDivision.FE.BoundedFlowWordProgram
