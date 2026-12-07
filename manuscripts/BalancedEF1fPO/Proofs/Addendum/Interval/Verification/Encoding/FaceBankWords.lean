import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceScalarWords
import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.FaceMarginAddress

/-! Physical cells and shifted right-hand sides for the two rows of each signed comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FairDivision.FE.MixedManna.Interval.FaceBankWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime BoundedLaxFieldsFP RationalWordOpsFP
abbrev W := List Bool
noncomputable def R (q : W) := FaceRowAddress.width (get 0 q) (get 1 q)
noncomputable def mat (q : W) (i d j : ℕ) :=
  FaceMarginAddress.mid (R q) i d j (FaceScalarWords.row q (FaceMarginAddress.original (R q) i) (j-1))
    (rat 0) (rat (-1)) (run .sub (rat 0))
noncomputable def rhs (q : W) (i d : ℕ) :=
  FaceMarginAddress.shift (R q) i d (FaceScalarWords.total q (FaceMarginAddress.original (R q) i))
    (rat 0) (rat (-1)) (run .sub (rat 0)) (run .add)
theorem poly {q:W→W} {i d j:W→ℕ} (hq:q∈FP) (hi:UnaryFn i) (hd:UnaryFn d) (hj:UnaryFn j) :
    (fun z=>mat (q z) (i z) (d z) (j z))∈FP ∧ (fun z=>rhs (q z) (i z) (d z))∈FP := by
  have n:=(get_unary 0).comp hq
  have m:=(get_unary 1).comp hq
  have r : UnaryFn (fun z=>R (q z)):=(n.add n).add (m.mul (n.mul n))
  have on:=FPPred.lt hi r
  have orig : UnaryFn (fun z=>FaceMarginAddress.original (R (q z)) (i z)):=UnaryFn.ite on hi (hi.sub r)
  have fields:=FaceScalarWords.poly hq orig (hj.sub (UnaryFn.const 1))
  have z:=constFn_mem_FP (rat 0)
  have minus:=constFn_mem_FP (rat (-1))
  have s0:=FPPred.eq hd (UnaryFn.const 0)
  have s1:=FPPred.eq hd (UnaryFn.const 1)
  have j0:=FPPred.eq hj (UnaryFn.const 0)
  have cut:=s1.ite_mem_FP z minus
  have neg {f:W→W} (h:f∈FP):=run_mem_FP .sub z h
  exact ⟨on.ite_mem_FP (j0.ite_mem_FP cut (s0.ite_mem_FP (neg fields.1) fields.1))
    (j0.ite_mem_FP z (s1.ite_mem_FP (neg fields.1) z)),
    on.ite_mem_FP (run_mem_FP .add cut (s0.ite_mem_FP (neg fields.2) fields.2)) (s1.ite_mem_FP (neg fields.2) z)⟩
theorem correct (a:DivisibleUniformRuntime.Input) (hm:0<a.table.m) :
    let r:=FaceRowAddress.width a.n a.table.m
    let M:=HomogeneousFaces.marginRow (FaceRegions.rows a.table.values)
    ∀ (i:Fin (r+r)) (d:Fin 3) (j:Fin (a.n+a.n+1)),
    mat (ComparisonRawInput.raw a) i d j=rat (M i (BoxedTernarySamples.sign d) j) ∧
    rhs (ComparisonRawInput.raw a) i d=rat (0-∑ j,M i (BoxedTernarySamples.sign d) j*(-1)) := by
  let r:=FaceRowAddress.width a.n a.table.m
  let c:=a.n+a.n
  let q:=ComparisonRawInput.raw a
  let A:=FaceRegions.rows a.table.values
  let coeff (i j : ℕ):ℚ:=if h:i<r then if t:j<c then A ⟨i,h⟩ ⟨j,t⟩ else 0 else 0
  let sums (i : ℕ):ℚ:=if h:i<r then GridRowSums.total a.table.values ⟨i,h⟩ else 0
  have ce (i:Fin r) (j:Fin c):coeff i j=A i j:=by simp only [coeff,dif_pos i.isLt,dif_pos j.isLt]; rfl
  have se (i:Fin r):sums i=∑ j,A i j:=by simp only [sums,dif_pos i.isLt]; exact (GridRowSums.sum_row a.table.values i).symm
  have header : R q=r := by simp only [R,q,(ComparisonRawInput.dims a hm).1,(ComparisonRawInput.dims a hm).2,r]
  dsimp only
  intro i d j
  let k:=FaceMarginAddress.original r i
  have hk:k<r:=by dsimp [k,FaceMarginAddress.original]; split <;> have := i.isLt <;> omega
  have hc:0<c:=by dsimp [c]; have := a.positive; omega
  have hj:j.val-1<c:=by have := j.isLt; change _<c+1 at this; omega
  have ex:=FaceScalarWords.exact_fields a hm (⟨k,hk⟩:Fin r) (⟨j.val-1,hj⟩:Fin c)
  have cword:FaceScalarWords.row q k (j.val-1)=rat (coeff k (j.val-1)):=by rw [ce ⟨k,hk⟩ ⟨j.val-1,hj⟩]; exact ex.1
  have sword:FaceScalarWords.total q k=rat (sums k):=by change _=rat (if h:k<r then _ else 0); rw [dif_pos hk]; exact ex.2
  have a':=FaceMarginAddress.mid_exact A coeff ce i d j
  have b':=FaceMarginAddress.shift_exact A sums se i d
  change mat q i d j=_ ∧ rhs q i d=_
  rw [mat,rhs,header,show FaceMarginAddress.original r i=k from rfl,cword,sword]
  constructor
  · rw [←a']; change FaceMarginAddress.mid r _ _ _ (rat (coeff k _)) _ _ _=rat (FaceMarginAddress.mid r _ _ _ (coeff k _) _ _ _)
    unfold FaceMarginAddress.mid; split_ifs <;> simp [run_rat,Op.eval]
  · rw [←b']; change FaceMarginAddress.shift r _ _ (rat (sums k)) _ _ _ _=rat (FaceMarginAddress.shift r _ _ (sums k) _ _ _ _)
    unfold FaceMarginAddress.shift; split_ifs <;> simp [run_rat,Op.eval]
end FairDivision.FE.MixedManna.Interval.FaceBankWords
