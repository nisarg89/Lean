import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.SignedFoldedColumns
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordProgram

/-! Binary first LP query with two independently signed row quotas. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.Interval.SignedFoldedWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedPriceProgram FoldedNativeInput
open RationalWordOpsFP
abbrev W := List Bool

def source {n m : ℕ} (k : ℕ) (lo hi M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :=
  pair (FoldedNativeInput.source k M lam w v) (pair (rat lo) (rat hi))

def ctx (z : W) := pairFst (pairFst z)
def one (z : W) := pair (ctx z) (pairSnd z)
def two (z : W) := pair (one (pairFst z)) (pairSnd z)
def low (z : W) := pairFst (pairSnd (pairFst z))
def high (z : W) := pairSnd (pairSnd (pairFst z))
noncomputable def cost (z : W) : W :=
  let u:=ctx z
  let n:=agents u; let m:=items u; let k:=depth u; let c:=(pairSnd z).length
  let s:=c/(k+1); let j:=c%(k+1); let M:=radius u
  let slope := if s<n then low z else rat 1
  let linear := if j=0 then run .mul slope (run .mul (rat 2) M) else rat 0
  let dw := run .sub (if j<k then RationalWordInputsFP.dyadic j else rat 0) (if j=0 then rat 1 else rat 0)
  let quad := run .mul (penalty u) (run .mul (run .mul (rat 4) (run .mul M M)) dw)
  if c<(n+m)*(k+1) then run .sub (rat 0) (run .add linear quad) else run .sub (low z) (high z)

noncomputable def word := UniformLaxProgramFP.table (fun z => FoldedWordProgram.rows (pairFst z))
    (fun z => FoldedWordProgram.cols (pairFst z)) (FoldedWordMatrix.word ∘ two) (FoldedWordLinear.rhs ∘ one) cost
noncomputable def solve := UniformLaxSolverFP.run ∘ word

private theorem ctx_fp : ctx∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
private theorem one_fp : one∈FP := mem_FP_pair ctx_fp Cobham.sndBlock_mem_FP
private theorem two_fp : two∈FP := mem_FP_pair (mem_FP_comp Cobham.fstBlock_mem_FP one_fp) Cobham.sndBlock_mem_FP
private theorem low_fp : low∈FP := mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP) Cobham.fstBlock_mem_FP
private theorem high_fp : high∈FP := mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP) Cobham.sndBlock_mem_FP

theorem cost_fp : cost ∈ FP := by
  have hn := dimensions.1.comp ctx_fp
  have hm := dimensions.2.1.comp ctx_fp
  have hk := dimensions.2.2.comp ctx_fp
  have hk1 := hk.add (UnaryFn.const 1)
  have s := UnaryFn.index.div hk1
  have j := UnaryFn.index.mod hk1
  have M := mem_FP_comp (g:=radius) ctx_fp coordinates.1
  have l := mem_FP_comp (g:=penalty) ctx_fp coordinates.2.1
  have slope := (FPPred.lt s hn).ite_mem_FP low_fp (constFn_mem_FP (rat 1))
  have cz := FPPred.eq j (UnaryFn.const 0)
  have linear := cz.ite_mem_FP (run_mem_FP .mul slope (run_mem_FP .mul (constFn_mem_FP (rat 2)) M)) (constFn_mem_FP (rat 0))
  have dw := run_mem_FP .sub ((FPPred.lt j hk).ite_mem_FP (RationalWordInputsFP.dyadic_fp j)
    (constFn_mem_FP (rat 0))) (cz.ite_mem_FP (constFn_mem_FP (rat 1)) (constFn_mem_FP (rat 0)))
  have quad := run_mem_FP .mul l (run_mem_FP .mul (run_mem_FP .mul (constFn_mem_FP (rat 4)) (run_mem_FP .mul M M)) dw)
  exact (FPPred.lt UnaryFn.index ((hn.add hm).mul hk1)).ite_mem_FP
    (run_mem_FP .sub (constFn_mem_FP (rat 0)) (run_mem_FP .add linear quad)) (run_mem_FP .sub low_fp high_fp)

theorem cost_exact {n m k : ℕ} (lo hi M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ)
    (j : Fin (columnCount n m k)) : cost (UniformLaxProgramFP.child (source k lo hi M lam w v) j.val) =
      rat ((FoldedObjective.program k v w lo hi M lam).c j) := by
  have pick (p : Prop) [Decidable p] (u v : ℚ) : (if p then rat u else rat v)=rat (if p then u else v) :=
    (apply_ite rat p u v).symm
  have hslope (s : Fin (n+m)) : (if s.val<n then lo else 1)=
      FoldedPriceColumns.slope (m:=m) lo s := by
    refine Fin.addCases (fun i => ?_) (fun g => ?_) s
    · simp [FoldedPriceColumns.slope,i.isLt]
    · simp [FoldedPriceColumns.slope]
  refine Fin.addCases (fun col => ?_) (fun i => ?_) j
  · obtain ⟨⟨s,h⟩,rfl⟩ := finProdFinEquiv.surjective col
    change _ = rat ((FoldedObjective.program k v w lo hi M lam).c (FoldedPriceColumns.traceCol s h))
    rw [SignedFoldedColumns.trace_cost]
    have hbound := (finProdFinEquiv (s,h)).isLt
    change h.val+(k+1)*s.val < (n+m)*(k+1) at hbound
    have hd := Nat.add_mul_div_left h.val s.val (Nat.succ_pos k)
    have hm := Nat.add_mul_mod_self_left h.val (k+1) s.val
    have hzero : (h.val=0) ↔ h=0 := Fin.val_eq_val h 0
    simp only [cost,ctx,low,high,source,UniformLaxProgramFP.child,FoldedNativeInput.source,agents,items,depth,radius,penalty,
      payload,tail,pairFst_pair,pairSnd_pair,List.length_replicate,Fin.val_castAdd,finProdFinEquiv_apply_val,
      hbound,ite_true,hd,Nat.div_eq_of_lt h.isLt,Nat.zero_add,hm,Nat.mod_eq_of_lt h.isLt,
      hzero, RationalWordInputsFP.dyadic_rat,pick,run_rat,Op.eval,hslope]
    congr 1
    simp [FoldedSquare.coordinateWeight,hzero]
    split <;> ring <;> simp
  · change _ = rat ((FoldedObjective.program k v w lo hi M lam).c (FoldedPriceColumns.posCol i))
    rw [SignedFoldedColumns.positive_cost]
    simp [cost,ctx,low,high,source,UniformLaxProgramFP.child,FoldedNativeInput.source,agents,items,depth,tail,run_rat,Op.eval]

theorem word_fp : word∈FP := by
  obtain ⟨hn, hm, hk⟩ := FoldedNativeInput.dimensions
  have n := hn.comp Cobham.fstBlock_mem_FP
  have m := hm.comp Cobham.fstBlock_mem_FP
  have k := hk.comp Cobham.fstBlock_mem_FP
  have nf := n.add m
  have ct := nf.mul (k.add (UnaryFn.const 1))
  have ds := nf.mul k
  exact UniformLaxProgramFP.table_fp ((n.mul m).add (n.add (n.add (ct.add (ds.add ds)))))
    (ct.add n) (mem_FP_comp two_fp FoldedWordMatrix.word_fp) (mem_FP_comp one_fp FoldedWordLinear.rhs_fp) cost_fp

theorem word_exact {n m k : ℕ} (lo hi M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    word (source k lo hi M lam w v) = UniformLaxProgramFP.chunk
      (Lax109476.RationalEncoding.encodeProgram (FoldedObjective.program k v w lo hi M lam)) := by
  apply UniformLaxProgramFP.table_agrees _ _ _ _ _ _ (FoldedObjective.program k v w lo hi M lam)
  · simp [FoldedWordProgram.rows,agents,items,depth,tail,source,FoldedNativeInput.source]
  · simp [FoldedWordProgram.cols,agents,items,depth,tail,source,FoldedNativeInput.source]
  · intro i j
    obtain ⟨r,rfl⟩ := (rowIndex n m k).surjective i
    simpa only [Function.comp_apply,two,one,ctx,source,UniformLaxProgramFP.child,pairFst_pair,pairSnd_pair,FoldedObjective.program,rat,block,UniformLaxProgramFP.chunk]
      using FoldedWordMatrix.word_exact M lam v w r j
  · intro i
    obtain ⟨r,rfl⟩ := (rowIndex n m k).surjective i
    simpa only [Function.comp_apply,one,ctx,source,UniformLaxProgramFP.child,pairFst_pair,pairSnd_pair,FoldedObjective.program,rat,block,UniformLaxProgramFP.chunk]
      using FoldedWordLinear.rhs_exact M lam v w r
  · exact cost_exact lo hi M lam w v

theorem solve_fp : solve∈FP := mem_FP_comp word_fp UniformLaxSolverFP.run_fp

theorem solve_exact {n m k : ℕ} (lo hi M lam : ℚ) (w : Fin n → ℚ) (v : Fin n → Fin m → ℚ) :
    solve (source k lo hi M lam w v) = UniformLaxProgramFP.chunk
      (Lax109476Proofs.RamUniformSolver.solve
        (Lax109476.RationalEncoding.encodeProgram (FoldedObjective.program k v w lo hi M lam))) := by
  unfold solve Function.comp
  rw [word_exact]
  exact UniformLaxSolverFP.run_exact _
end FairDivision.FE.MixedManna.Interval.SignedFoldedWords
