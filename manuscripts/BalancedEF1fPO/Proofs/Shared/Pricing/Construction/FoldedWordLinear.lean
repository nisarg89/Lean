import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedNativeInput
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedNativeIndices
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceEntries
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceColumns
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP
import ArithmeticPrograms.Rational.EncodedNaturalRationalFP

/-! Direct reduced rational RHS and objective word cells for the original folded LP. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FairDivision.FE.MixedManna.FoldedWordLinear
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedPriceProgram FoldedNativeIndices
open RationalWordOpsFP FoldedNativeInput
def idx (z : W) := (pairSnd z).length
def fold (f : ℕ → ℕ → ℕ → ℕ) (z : W) :=
  choose (agents (pairFst z)) (items (pairFst z)) (depth (pairFst z)) (idx z) f
def t := fold fun p _ _ => p
def a := fold fun _ i _ => i
def b := fold fun _ _ j => j
noncomputable def rhs (z : W) : W :=
  let M := radius (pairFst z)
  if t z=0 then run .sub (rat 0) (run .add (run .mul (wAt pairFst a z) (vAt pairFst a b z)) (run .mul (rat 2) M))
  else if t z<3 then M else if t z<5 then rat 1 else rat (-1)

noncomputable def cost (z : W) : W :=
  let u := pairFst z
  let n:=agents u; let m:=items u; let k:=depth u; let c:=idx z
  let s:=c/(k+1); let j:=c%(k+1); let M:=radius u
  let slope := if s<n then natRat (m/n) else rat 1
  let linear := if j=0 then run .mul slope (run .mul (rat 2) M) else rat 0
  let dw := run .sub (if j<k then RationalWordInputsFP.dyadic j else rat 0) (if j=0 then rat 1 else rat 0)
  let quad := run .mul (penalty u) (run .mul (run .mul (rat 4) (run .mul M M)) dw)
  if c<(n+m)*(k+1) then run .sub (rat 0) (run .add linear quad) else rat (-1)

private theorem codes : UnaryFn t ∧ UnaryFn a ∧ UnaryFn b := by
  have hn := dimensions.1.comp Cobham.fstBlock_mem_FP
  have hm := dimensions.2.1.comp Cobham.fstBlock_mem_FP
  have hk := dimensions.2.2.comp Cobham.fstBlock_mem_FP
  exact ⟨choose_unary hn hm hk UnaryFn.index (fun t _ _ => t) (fun _ _ _ _ _ => UnaryFn.const _),
    choose_unary hn hm hk UnaryFn.index (fun _ i _ => i) (fun _ _ _ h _ => h),
    choose_unary hn hm hk UnaryFn.index (fun _ _ j => j) (fun _ _ _ _ h => h)⟩

theorem rhs_fp : rhs∈FP  := by
  have hM := mem_FP_comp (g:=radius) Cobham.fstBlock_mem_FP coordinates.1
  have hw := w_fp Cobham.fstBlock_mem_FP codes.2.1
  have hv := v_fp Cobham.fstBlock_mem_FP codes.2.1 codes.2.2
  have term := run_mem_FP .add (run_mem_FP .mul hw hv) (run_mem_FP .mul (constFn_mem_FP (rat 2)) hM)
  exact (FPPred.eq codes.1 (UnaryFn.const 0)).ite_mem_FP (run_mem_FP .sub (constFn_mem_FP (rat 0)) term)
    ((FPPred.lt codes.1 (UnaryFn.const 3)).ite_mem_FP hM
      ((FPPred.lt codes.1 (UnaryFn.const 5)).ite_mem_FP (constFn_mem_FP (rat 1)) (constFn_mem_FP (rat (-1)))))
theorem cost_fp : cost∈FP  := by
  have hn := dimensions.1.comp Cobham.fstBlock_mem_FP
  have hm := dimensions.2.1.comp Cobham.fstBlock_mem_FP
  have hk := dimensions.2.2.comp Cobham.fstBlock_mem_FP
  have hk1 := hk.add (UnaryFn.const 1)
  have s := UnaryFn.index.div hk1
  have j := UnaryFn.index.mod hk1
  have M := mem_FP_comp (g:=radius) Cobham.fstBlock_mem_FP coordinates.1
  have l := mem_FP_comp (g:=penalty) Cobham.fstBlock_mem_FP coordinates.2.1
  have slope := (FPPred.lt s hn).ite_mem_FP (nat_fp (hm.div hn)) (constFn_mem_FP (rat 1))
  have cz := FPPred.eq j (UnaryFn.const 0)
  have linear := cz.ite_mem_FP (run_mem_FP .mul slope (run_mem_FP .mul (constFn_mem_FP (rat 2)) M)) (constFn_mem_FP (rat 0))
  have dw := run_mem_FP .sub ((FPPred.lt j hk).ite_mem_FP (RationalWordInputsFP.dyadic_fp j)
    (constFn_mem_FP (rat 0))) (cz.ite_mem_FP (constFn_mem_FP (rat 1)) (constFn_mem_FP (rat 0)))
  have quad := run_mem_FP .mul l (run_mem_FP .mul (run_mem_FP .mul (constFn_mem_FP (rat 4)) (run_mem_FP .mul M M)) dw)
  exact (FPPred.lt UnaryFn.index ((hn.add hm).mul hk1)).ite_mem_FP
    (run_mem_FP .sub (constFn_mem_FP (rat 0)) (run_mem_FP .add linear quad)) (constFn_mem_FP (rat (-1)))
theorem rhs_exact {n m k : ℕ} (M lam : ℚ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ)
    (r : Row n m k) : rhs (UniformLaxProgramFP.child (FoldedNativeInput.source k M lam w v) (rowIndex n m k r).val) =
      rat ((program k v w M lam).b (rowIndex n m k r))  := by
  let z := UniformLaxProgramFP.child (FoldedNativeInput.source k M lam w v) (rowIndex n m k r).val
  have eval (f : ℕ → ℕ → ℕ → ℕ) : fold f z=typed f r := by
    simp [fold,z,UniformLaxProgramFP.child,FoldedNativeInput.source,idx,agents,items,depth,tail,choose_typed]
  have par : radius (pairFst z)=rat M := by simp [z,UniformLaxProgramFP.child,FoldedNativeInput.source,radius,payload,tail]
  have origin : pairFst z=FoldedNativeInput.source k M lam w v := by simp [z,UniformLaxProgramFP.child]
  rw [FoldedPriceEntries.right]
  change rhs z=_
  rcases r with ⟨i,g⟩ | (i | (i | (⟨s,l⟩ | (⟨s,l⟩ | ⟨s,l⟩))))
  · have wi := w_correct k M lam w v _ a z i origin (eval (fun _ i _ => i))
    have vi := v_correct k M lam w v _ a b z i g origin (eval (fun _ i _ => i)) (eval (fun _ _ j => j))
    simp [rhs,t,eval,typed,par,wi,vi,run_rat,Op.eval,FoldedPriceEntries.rhs]
  all_goals simp [rhs,t,eval,typed,par,FoldedPriceEntries.rhs]
theorem cost_exact {n m k : ℕ} (M lam : ℚ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ)
    (j : Fin (columnCount n m k)) : cost (UniformLaxProgramFP.child (FoldedNativeInput.source k M lam w v) j.val) =
      rat ((program k v w M lam).c j)  := by
  have pick (p : Prop) [Decidable p] (u v : ℚ) : (if p then rat u else rat v)=rat (if p then u else v) :=
    (apply_ite rat p u v).symm
  have hslope (s : Fin (n+m)) : (if s.val<n then ((m/n:ℕ):ℚ) else 1)=
      FoldedPriceColumns.slope (m:=m) ((m/n:ℕ):ℚ) s := by
    refine Fin.addCases (fun i => ?_) (fun g => ?_) s
    · simp [FoldedPriceColumns.slope,i.isLt]
    · simp [FoldedPriceColumns.slope]
  refine Fin.addCases (fun col => ?_) (fun i => ?_) j
  · obtain ⟨⟨s,h⟩,rfl⟩ := finProdFinEquiv.surjective col
    change _ = rat ((program k v w M lam).c (FoldedPriceColumns.traceCol s h))
    rw [FoldedPriceColumns.cost_trace]
    have hbound := (finProdFinEquiv (s,h)).isLt
    change h.val+(k+1)*s.val < (n+m)*(k+1) at hbound
    have hd := Nat.add_mul_div_left h.val s.val (Nat.succ_pos k)
    have hm := Nat.add_mul_mod_self_left h.val (k+1) s.val
    have hzero : (h.val=0) ↔ h=0 := Fin.val_eq_val h 0
    simp only [cost,idx,UniformLaxProgramFP.child,FoldedNativeInput.source,agents,items,depth,radius,penalty,
      payload,tail,pairFst_pair,pairSnd_pair,List.length_replicate,Fin.val_castAdd,finProdFinEquiv_apply_val,
      hbound,ite_true,hd,Nat.div_eq_of_lt h.isLt,Nat.zero_add,hm,Nat.mod_eq_of_lt h.isLt,
      hzero, nat_word,RationalWordInputsFP.dyadic_rat,pick,run_rat,Op.eval,hslope]
    congr 1
    simp [FoldedSquare.coordinateWeight,hzero]
    split <;> ring <;> simp
  · change _ = rat ((program k v w M lam).c (FoldedPriceColumns.posCol i))
    rw [FoldedPriceColumns.cost_positive]
    simp [cost,idx,UniformLaxProgramFP.child,FoldedNativeInput.source,agents,items,depth,tail]

end FairDivision.FE.MixedManna.FoldedWordLinear
