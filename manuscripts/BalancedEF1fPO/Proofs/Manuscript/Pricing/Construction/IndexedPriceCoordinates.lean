import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Rows.ComparisonGridDecoder
import ArithmeticPrograms.Rational.RationalWordInputsFP

/-! Positional β and anchored ξ entries of the canonical fractional face sample. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndexedPriceCoordinates
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime ComparisonGridIndex RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
abbrev W := List Bool
noncomputable def beta (v : W→W) (i : W→ℕ) := RationalWordInputsFP.readAt (fun z=>3*i z) v
noncomputable def zeta (v : W→W) (n i : W→ℕ) (z : W) :=
  if i z=0 then rat 0 else RationalWordInputsFP.readAt (fun u=>3*(n u+i u-1)) v z
theorem fp {v : W→W} {n i : W→ℕ} (hv : v∈FP) (hn : UnaryFn n) (hi : UnaryFn i) :
    beta v i∈FP ∧ zeta v n i∈FP := by
  exact ⟨RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul hi) hv,
    (FPPred.eq hi (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP _) (RationalWordInputsFP.readAt_fp
      ((UnaryFn.const 3).mul ((hn.add hi).sub (UnaryFn.const 1))) hv)⟩
theorem read_exact {p : ℕ} (x : ComparisonMarginColumn (p+1) 0→ℚ) (v : W→W) (n i : W→ℕ) (z : W)
    (hv : v z=block (encodeVector (x ∘ column p))) (hn : n z=p+1) (a : Fin (p+1)) (hi : i z=a.val) :
    beta v i z=rat (x (.inl (.inl a))) ∧ zeta v n i z=rat (comparisonPotential 0 (comparisonMarginPoint x) a) := by
  have read (off : W→ℕ) (j : Fin (cols p)) (hj : off z=3*j.val) :
      RationalWordInputsFP.readAt off v z=rat (x (column p j)) := by
    refine RationalWordInputsFP.readAt_agrees z _ _ _ hv hj ?_ (FixedBlockWordSlices.vector_slice _ j)
    rw [encodeVector_length]
    have := j.isLt; omega
  constructor
  · let j : Fin (cols p) := (a.castAdd p).castAdd 1
    have h := read (fun u=>3*i u) j (by simp [j,hi])
    apply h.trans
    apply congrArg (fun j=>rat (x j))
    change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    apply congrArg Sum.inl
    change (Equiv.sumCongr (Equiv.refl _) (finSuccAboveEquiv 0)) (finSumFinEquiv.symm _) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  · refine Fin.cases ?_ (fun l=>?_) a hi
    · intro hi
      simp [zeta,hi,comparisonPotential]
    · intro hi
      let j : Fin (cols p) := (l.natAdd (p+1)).castAdd 1
      have h := read (fun u=>3*(n u+i u-1)) j (by simp [hn,hi,j])
      have hj : column p j=.inl (.inr ⟨l.succ,Fin.succ_ne_zero l⟩) := by
        change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
        rw [finSumFinEquiv_symm_apply_castAdd]
        apply congrArg Sum.inl
        change (Equiv.sumCongr (Equiv.refl _) (finSuccAboveEquiv 0)) (finSumFinEquiv.symm _) = _
        rw [finSumFinEquiv_symm_apply_natAdd]
        rfl
      simpa [zeta,hi,comparisonPotential,comparisonMarginPoint,hj] using h
end FairDivision.FE.MixedManna.IndexedPriceCoordinates
