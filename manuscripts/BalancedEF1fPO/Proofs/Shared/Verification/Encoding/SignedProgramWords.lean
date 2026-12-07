import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SignedStationarity
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices
import ArithmeticPrograms.Rational.RationalWordInputsFP

/-! Rewrite precisely the two stationarity blocks in the literal padded KKT program and run the LP solver. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FairDivision.FE.MixedManna.Interval.SignedProgramWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
abbrev W := List Bool

def source {r s : ℕ} (n m : ℕ) (lo hi : ℚ) (P : Program ℚ r s) :=
  pair (pair (List.replicate n true) (List.replicate m true)) (pair (pair (rat lo) (rat hi)) (block (encodeProgram P)))
def na (z : W) := (pairFst (pairFst z)).length
def mi (z : W) := (pairSnd (pairFst z)).length
def low (z : W) := pairFst (pairFst (pairSnd z))
def high (z : W) := pairSnd (pairFst (pairSnd z))
def data (z : W) := pairSnd (pairSnd z)
def rows (z : W) := spernerQPPaddedKKTRowCount (na z) (mi z)
def cols (z : W) := spernerQPPaddedKKTSplitCount (na z) (mi z)
def idx (z : W) := (pairSnd z).length
def root (z : W) := pairFst (pairFst z)
noncomputable def mat := RationalWordInputsFP.readAt
  (fun z => 2+3*(cols (root z)*idx (pairFst z)+idx z)) (fun z => data (root z))
noncomputable def oldB := RationalWordInputsFP.readAt
  (fun z => 2+3*(rows (pairFst z)*cols (pairFst z)+idx z)) (fun z => data (pairFst z))
noncomputable def rhs (z : W) :=
  let u := pairFst z
  let l := low u; let h := high u
  SignedStationarity.select (na u) (mi u) (idx z) (oldB z)
    (run .sub (rat 0) l) (rat (-1)) (run .sub l h) l (rat 1) (run .sub h l)
noncomputable def word := UniformLaxProgramFP.table rows cols mat rhs (fun _ => rat 0)
noncomputable def solve := UniformLaxSolverFP.run ∘ word

private theorem counts : UnaryFn na ∧ UnaryFn mi ∧ UnaryFn rows ∧ UnaryFn cols := by
  have n : UnaryFn na := UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
  have m : UnaryFn mi := UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)
  have R := ((n.mul m).add ((UnaryFn.const 5).mul n)).add ((UnaryFn.const 2).mul m)
  have V := n.add (m.add n)
  exact ⟨n,m,((UnaryFn.const 4).mul R).add ((UnaryFn.const 2).mul V),
    (UnaryFn.const 2).mul (V.add R)⟩

private theorem data_fp : data∈FP := mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP
private theorem part_fp : low∈FP ∧ high∈FP := by
  have q := mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP
  exact ⟨mem_FP_comp q Cobham.fstBlock_mem_FP,mem_FP_comp q Cobham.sndBlock_mem_FP⟩

private theorem layout {r s : ℕ} (P : Program ℚ r s) :
    encodeProgram P=([r,s]++encodeRows P.A)++encodeVector P.b++encodeVector P.c := by
  have all (xs : List (List ℚ)) : xs.flatten.flatMap encodeRational=(xs.map (List.flatMap encodeRational)).flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatten_cons,List.flatMap_append,List.map_cons,ih]
  simp only [encodeProgram,encodeRows,encodeVector,all,List.map_ofFn,Function.comp_def]

private theorem mat_read {r s : ℕ} (P : Program ℚ r s) (i : Fin r) (j : Fin s) :
    ((encodeProgram P).drop (2+3*(s*i.val+j.val))).take 3=encodeRational (P.A i j) := by
  have hj := (finProdFinEquiv (i,j)).isLt
  change j.val+s*i.val<r*s at hj
  have h : 3*(s*i.val+j.val)+3≤(encodeRows P.A).length := by
    rw [encodeRows_length,Nat.mul_assoc]; omega
  rw [layout,List.append_assoc ([r,s]++encodeRows P.A)]
  exact (FixedBlockWordSlices.append_slice [r,s] _ _ _ _ h).trans (FixedBlockWordSlices.rows_slice P.A i j)

private theorem rhs_read {r s : ℕ} (P : Program ℚ r s) (i : Fin r) :
    ((encodeProgram P).drop (2+3*(r*s+i.val))).take 3=encodeRational (P.b i) := by
  have h : 3*i.val+3≤(encodeVector P.b).length := by rw [encodeVector_length]; omega
  have k : ([r,s]++encodeRows P.A).length+3*i.val=2+3*(r*s+i.val) := by
    rw [List.length_append,encodeRows_length]; simp; ring
  rw [layout,←k]
  exact (FixedBlockWordSlices.append_slice _ _ _ _ _ h).trans (FixedBlockWordSlices.vector_slice P.b i)

theorem word_fp : word∈FP := by
  obtain ⟨n,m,r,c⟩ := counts
  have f := Cobham.fstBlock_mem_FP
  have rt : root∈FP := mem_FP_comp f f
  have i : UnaryFn idx := UnaryFn.index
  have ma := RationalWordInputsFP.readAt_fp ((UnaryFn.const 2).add ((UnaryFn.const 3).mul (((c.comp rt).mul (i.comp f)).add i))) (mem_FP_comp rt data_fp)
  have b := RationalWordInputsFP.readAt_fp ((UnaryFn.const 2).add ((UnaryFn.const 3).mul (((r.comp f).mul (c.comp f)).add i))) (mem_FP_comp f data_fp)
  have l := mem_FP_comp f part_fp.1
  have h := mem_FP_comp f part_fp.2
  have z := (UnaryFn.const 2).mul ((((n.comp f).mul (m.comp f)).add ((UnaryFn.const 5).mul (n.comp f))).add ((UnaryFn.const 2).mul (m.comp f)))
  have z1 := z.add (n.comp f)
  have z2 := z1.add (m.comp f)
  have z3 := z2.add (n.comp f)
  have z4 := z3.add (n.comp f)
  have z5 := z4.add (m.comp f)
  have z6 := z5.add (n.comp f)
  apply UniformLaxProgramFP.table_fp r c ma _ (constFn_mem_FP _)
  exact (FPPred.lt i z).ite_mem_FP b ((FPPred.lt i z1).ite_mem_FP (run_mem_FP .sub (constFn_mem_FP (rat 0)) l)
    ((FPPred.lt i z2).ite_mem_FP (constFn_mem_FP (rat (-1))) ((FPPred.lt i z3).ite_mem_FP (run_mem_FP .sub l h)
    ((FPPred.lt i z4).ite_mem_FP l ((FPPred.lt i z5).ite_mem_FP (constFn_mem_FP (rat 1))
    ((FPPred.lt i z6).ite_mem_FP (run_mem_FP .sub h l) b))))))

theorem word_exact {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (mask : SpernerQPRow n m → Bool) :
    word (source n m lo hi (spernerQPPaddedKKTProgram v rho M lam w mask)) =
      block (encodeProgram (PriceKKTData.program v lo hi rho M lam w mask)) := by
  let P := spernerQPPaddedKKTProgram v rho M lam w mask
  let Q := PriceKKTData.program v lo hi rho M lam w mask
  let z := source n m lo hi P
  let R := spernerQPPaddedKKTRowCount n m
  let S := spernerQPPaddedKKTSplitCount n m
  have len : (encodeProgram P).length=2+(3*(R*S)+3*R+3*S) := by
    rw [layout]; simp [encodeRows_length,encodeVector_length,R,S,Nat.mul_assoc]; omega
  apply UniformLaxProgramFP.table_agrees _ _ _ _ _ z Q
  · simp [z,source,rows,na,mi]
  · simp [z,source,cols,na,mi]
  · intro i j
    have hbound := (finProdFinEquiv (i,j)).isLt
    change j.val+S*i.val<R*S at hbound
    change mat _=rat (P.A i j)
    apply RationalWordInputsFP.readAt_agrees _ (encodeProgram P) _ (2+3*(S*i.val+j.val))
    · simp [z,source,UniformLaxProgramFP.child,root,data]
    · simp [z,source,UniformLaxProgramFP.child,root,idx,cols,na,mi,S]
    · rw [len]; omega
    · exact mat_read P i j
  · intro i
    let b:=UniformLaxProgramFP.child z i.val
    have orig : oldB b=rat (P.b i) := by
      apply RationalWordInputsFP.readAt_agrees _ (encodeProgram P) _ (2+3*(R*S+i.val))
      · simp [b,z,source,UniformLaxProgramFP.child,data]
      · simp [b,z,source,UniformLaxProgramFP.child,idx,rows,cols,na,mi,R,S]
      · have hb : i.val<R := i.isLt; rw [len]; omega
      · exact rhs_read P i
    have num := SignedStationarity.rhs v lo hi rho M lam w mask i
    change rhs b=rat (Q.b i)
    rw [←num]
    simp only [rhs]
    rw [orig]
    simp only [b,z,source,UniformLaxProgramFP.child,idx,pairFst_pair,pairSnd_pair,na,mi,
      high,low,List.length_replicate,run_rat,Op.eval,zero_sub]
    unfold SignedStationarity.select
    dsimp only []
    split_ifs <;> first | rfl | congr 1 <;> ring
  · intro j; rfl

theorem solve_fp : solve∈FP := mem_FP_comp word_fp UniformLaxSolverFP.run_fp

theorem solve_exact {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (mask : SpernerQPRow n m → Bool) :
    solve (source n m lo hi (spernerQPPaddedKKTProgram v rho M lam w mask)) =
      block (Lax109476Proofs.RamUniformSolver.solve (encodeProgram (PriceKKTData.program v lo hi rho M lam w mask))) := by
  unfold solve Function.comp
  rw [word_exact]
  exact UniformLaxSolverFP.run_exact _
end FairDivision.FE.MixedManna.Interval.SignedProgramWords
