import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceBankWords
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceFiniteIndex
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.GridSampleWord
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedLineWord

/-! The indexed sample of the full interval face arrangement from one actual encoded LP. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace FairDivision.FE.MixedManna.Interval.FaceSampleWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime BoundedLaxFieldsFP RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
def up (k : ℕ) (z : W) : W := match k with | 0=>z | k+1=>up k (pairFst z)
def idx (k : ℕ) (z : W) := (pairSnd (up k z)).length
noncomputable def R (z : W) := FaceBankWords.R (pairFst z)+FaceBankWords.R (pairFst z)
noncomputable def C (z : W) := get 0 (pairFst z)+get 0 (pairFst z)+1
noncomputable def mat (z : W) := FaceBankWords.mat (up 4 z) (idx 2 z) (idx 1 z) (idx 0 z)
noncomputable def rhs (z : W) := FaceBankWords.rhs (up 3 z) (idx 1 z) (idx 0 z)
noncomputable def program := GridEquationWord.word R C (idx 0)
  (BoxedLineWord.coeff C R mat) (BoxedLineWord.rhs C R rhs (fun _=>rat 2))
noncomputable def sample := GridSampleWord.sample C (fun _=>rat (-1)) program
def Code (n m : ℕ) := FaceFiniteIndex.Code (FaceRowAddress.width n m+FaceRowAddress.width n m) (n+n+1)
noncomputable def point {n m : ℕ} (v : Fin n→Fin m→ℚ) := BoxedLPFaceGrid.point
  (HomogeneousFaces.marginRow (FaceRegions.rows v)) (fun _=>0) (fun _=>-1) (fun _=>1)
theorem sample_fp : sample∈FP := by
  have u (k:ℕ):up k∈FP:=by
    induction k with
    | zero=>exact id_mem_FP
    | succ k ih=>exact mem_FP_comp Cobham.fstBlock_mem_FP ih
  have i (k:ℕ):UnaryFn (idx k):=UnaryFn.index.comp (u k)
  have n:=(get_unary 0).comp Cobham.fstBlock_mem_FP
  have m:=(get_unary 1).comp Cobham.fstBlock_mem_FP
  have c:UnaryFn C:=(n.add n).add (UnaryFn.const 1)
  have w:=(n.add n).add (m.mul (n.mul n))
  have r:UnaryFn R:=w.add w
  have a:=FaceBankWords.poly (u 4) (i 2) (i 1) (i 0)
  have b:=FaceBankWords.poly (u 3) (i 1) (i 0) (i 0)
  exact GridSampleWord.sample_fp c (constFn_mem_FP _) (GridEquationWord.word_fp r c (i 0)
    (BoxedLineWord.coeff_fp c r a.1) (BoxedLineWord.rhs_fp c r b.2 (constFn_mem_FP _)))
theorem sample_exact (a : DivisibleUniformRuntime.Input) (hm : 0<a.table.m) (k : Code a.n a.table.m) :
    sample (child (ComparisonRawInput.raw a) k.val)=block (Lax109476.RationalEncoding.encodeVector (point a.table.values k)) := by
  let R':=FaceRowAddress.width a.n a.table.m + FaceRowAddress.width a.n a.table.m
  let C':=a.n+a.n+1
  let q:=ComparisonRawInput.raw a
  let z:=child q k.val
  let M:=HomogeneousFaces.marginRow (FaceRegions.rows a.table.values)
  let L : Fin C'→ℚ:=fun _=>-1
  let H : Fin C'→ℚ:=fun _=>1
  have dims:=ComparisonRawInput.dims a hm
  have r:R z=R':=by simp only [R,z,q,child,pairFst_pair,FaceBankWords.R,dims,R']
  have c:C z=C':=by simp only [C,z,q,child,pairFst_pair,dims,C']
  have ma (i:Fin R') (s:Fin 3) (j:Fin C') : mat (child (child (child z i) s) j)=rat (M i (BoxedTernarySamples.sign s) j):=by
    simpa only [mat,up,idx,z,child,pairFst_pair,pairSnd_pair,List.length_replicate,q,M] using (FaceBankWords.correct a hm i s j).1
  have mb (i:Fin R') (s:Fin 3) : rhs (child (child z i) s)=rat (0-∑ j,M i (BoxedTernarySamples.sign s) j*L j):=by
    simpa only [rhs,up,idx,z,child,pairFst_pair,pairSnd_pair,List.length_replicate,q,M,L] using (FaceBankWords.correct a hm i s 0).2
  have wh (j:Fin C') : (rat 2)=rat (H j-L j):=by norm_num [H,L]
  obtain ⟨ea,eb⟩:=BoxedLineWord.exact_entries C R z c r M (fun _=>0) L H mat rhs (fun _=>rat 2) ma mb wh
  have p:=GridEquationWord.word_exact k z R C (idx 0) r c (by simp [idx,up,z,child]) M (fun _=>0) L H _ _ ea eb
  exact GridSampleWord.sample_exact (BoxedLPFaceGrid.requests M (fun _=>0) L H (finProdFinEquiv.symm k)) L C (fun _=>rat (-1)) program z c (fun _=>rfl) p
theorem completeness {n m : ℕ} (v : Fin n→Fin m→ℚ) (y : Fin (n+n+1)→ℚ) (hy : y∈FaceRegions.points v) :
    ∃ k : Code n m, point v k=y := by
  rw [FaceRegions.points,FaceFiniteIndex.points,List.mem_ofFn] at hy
  exact hy
end FairDivision.FE.MixedManna.Interval.FaceSampleWords
