import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedMiddleWord
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedLineWord
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.GridSampleWord
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedComparisonCoverage

/-! A literal binary sample from the original input and a unary index in the canonical coarse search. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FairDivision.FE.MixedManna.IndexedFaceSampleWords
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization UniformLaxProgramFP RationalWordOpsFP
open ComparisonGridIndex ComparisonRawInput IndexedMiddleWord
abbrev W := List Bool
def up (k : ℕ) (z : W) : W := match k with | 0 => z | k+1=>up k (pairFst z)
def idx (k : ℕ) (z : W) := (pairSnd (up k z)).length
noncomputable def n (z : W) := BoundedLaxFieldsFP.get 0 (up 1 z)
noncomputable def m (z : W) := BoundedLaxFieldsFP.get 1 (up 1 z)
noncomputable def C (z : W) := 2*n z
noncomputable def R (z : W) := rows (n z) (m z)
noncomputable def midA := IndexedMiddleWord.coeff (up 4) (idx 2) (idx 1) (idx 0)
noncomputable def midB := IndexedMiddleWord.rhs (up 3) (idx 1) (idx 0)
noncomputable def sw := IndexedMiddleWord.width (up 2) (idx 0)
noncomputable def lo := IndexedMiddleWord.low (up 2) (idx 0)
noncomputable def A := BoxedLineWord.coeff C R midA
noncomputable def B := BoxedLineWord.rhs C R midB sw
noncomputable def program := GridEquationWord.word R C (idx 0) A B
noncomputable def sample := GridSampleWord.sample C lo program
theorem sample_fp : sample∈FP := by
  have hUp (k : ℕ) : up k∈FP := by
    induction k with
    | zero => exact id_mem_FP
    | succ k ih => exact mem_FP_comp Cobham.fstBlock_mem_FP ih
  have ix (k : ℕ) : UnaryFn (idx k) := UnaryFn.index.comp (hUp k)
  have hn : UnaryFn n := (BoundedLaxFieldsFP.get_unary 0).comp (hUp 1)
  have hm : UnaryFn m := (BoundedLaxFieldsFP.get_unary 1).comp (hUp 1)
  have hc : UnaryFn C := (UnaryFn.const 2).mul hn
  have hr : UnaryFn R := (hn.add (UnaryFn.const 2)).add ((hm.mul (hn.mul hn)).mul (UnaryFn.const 2))
  have mid := IndexedMiddleWord.fp _ _ _ _ (hUp 4) (ix 2) (ix 1) (ix 0)
  have rhs := IndexedMiddleWord.fp _ _ _ _ (hUp 3) (ix 1) (ix 0) (ix 0)
  have l := IndexedMiddleWord.fp _ _ _ _ (hUp 2) (ix 0) (ix 0) (ix 0)
  exact GridSampleWord.sample_fp hc l.2.2.1 (GridEquationWord.word_fp hr hc (ix 0)
    (BoxedLineWord.coeff_fp hc hr mid.1) (BoxedLineWord.rhs_fp hc hr rhs.2.1 l.2.2.2))
theorem sample_exact {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m)
    (k : IndexedComparisonCoverage.Code p a.m) :
    sample (child (raw (instanceOf a)) k) =
      chunk (Lax109476.RationalEncoding.encodeVector (fun j => IndexedComparisonCoverage.point a.values
        (ComparisonRawInput.R (instanceOf a)) k (column p j))) := by
  let I := instanceOf a
  let z := child (raw I) k
  let rad := ComparisonRawInput.R I
  let e := column p
  let f := row (p+1) a.m
  let M := fun i s j=>ComparisonFaceGrid.row a.values 0 (f i) s (e j)
  let h := comparisonMarginRhs ∘ f
  let L := comparisonMarginLower 0 rad ∘ e
  let U := comparisonMarginUpper 0 rad ∘ e
  have d := dims I hm
  have hc : C z = cols p := by
    change 2*BoundedLaxFieldsFP.get 0 (pairFst (child (raw I) k))=cols p
    simp only [child,pairFst_pair,d.1]
    change 2*(p+1)=(p+1+p)+1
    omega
  have hr : R z = rows (p+1) a.m := by
    change rows (BoundedLaxFieldsFP.get 0 (pairFst (child (raw I) k))) (BoundedLaxFieldsFP.get 1 (pairFst (child (raw I) k)))=_
    simp only [child,pairFst_pair,d.1,d.2]; rfl
  have exA (i : Fin (rows (p+1) a.m)) (s : Fin 3) (j : Fin (cols p)) :
      midA (child (child (child z i) s) j)=rat (M i (BoxedTernarySamples.sign s) j) := by
    exact (IndexedMiddleWord.exact_words (up 4) (idx 2) (idx 1) (idx 0) a hm _ (by simp [up,z,child,I])
      i s j (by simp [idx,up,child]) (by simp [idx,up,child]) (by simp [idx,up,child])).1
  have rr : 0<rows (p+1) a.m := by unfold rows; omega
  have cc : 0<cols p := by unfold cols; omega
  have exB (i : Fin (rows (p+1) a.m)) (s : Fin 3) :
      midB (child (child z i) s)=rat (h i-∑j,M i (BoxedTernarySamples.sign s) j*L j) := by
    have v := (IndexedMiddleWord.exact_words (up 3) (idx 1) (idx 0) (fun _=>0) a hm
      (child (child z i) s) (by simp [up,z,child,I]) i s ⟨0,cc⟩ (by simp [idx,up,child]) (by simp [idx,up,child]) rfl).2.1
    apply v.trans
    apply congrArg rat
    rw [←ComparisonShiftedRhs.exact_rhs a.values]
    exact congrArg (fun t=>h i-t) (e.sum_comp (fun j=>ComparisonFaceGrid.row a.values 0 (f i) (BoxedTernarySamples.sign s) j * comparisonMarginLower 0 rad j)).symm
  have exLU (j : Fin (cols p)) : lo (child z j)=rat (L j) ∧ sw (child z j)=rat (U j-L j) := by
    exact (IndexedMiddleWord.exact_words (up 2) (fun _=>0) (fun _=>0) (idx 0) a hm _ (by simp [up,z,child,I])
      ⟨0,rr⟩ 0 j rfl rfl (by simp [idx,up,child])).2.2
  have entries := BoxedLineWord.exact_entries C R z hc hr M h L U midA midB sw exA exB (fun j=>(exLU j).2)
  have hp := GridEquationWord.word_exact k z R C (idx 0) hr hc (by simp [idx,up,z,child]) M h L U A B entries.1 entries.2
  have hs := GridSampleWord.sample_exact (BoxedLPFaceGrid.requests M h L U (finProdFinEquiv.symm k)) L C lo program z hc (fun j=>(exLU j).1) hp
  apply hs.trans
  apply congrArg (fun v=>chunk (Lax109476.RationalEncoding.encodeVector v))
  funext j
  simp only [IndexedComparisonCoverage.point,BoxedIndexedSampling.sample,Equiv.symm_apply_apply]
  rfl
end FairDivision.FE.MixedManna.IndexedFaceSampleWords
