import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceRegions
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput
import ArithmeticPrograms.Rational.RationalWordExtremumFP

/-! Signed prices and exact maximizing recipients at an unanchored sampled interval face. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace FairDivision.FE.MixedManna.Interval.SampleRecipients
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP BoundedLaxFieldsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
abbrev W := List Bool
def state (a : DivisibleUniformRuntime.Input) (y : Fin (a.n+a.n+1)→ℚ) := pair (ComparisonRawInput.raw a) (block (encodeVector y))
def idx (z:W) := (pairSnd z).length
noncomputable def n (z:W) := get 0 (pairFst z)
noncomputable def beta (q:W→W) (i:W→ℕ) := RationalWordInputsFP.readAt (fun z=>3*(i z+1)) (fun z=>pairSnd (q z))
noncomputable def xi (q:W→W) (i:W→ℕ) := RationalWordInputsFP.readAt (fun z=>3*(n (q z)+i z+1)) (fun z=>pairSnd (q z))
noncomputable def val (q:W→W) (i g:W→ℕ) := ComparisonRawInput.entry (fun z=>pairFst (q z)) i g
noncomputable def score (q:W→W) (i g:W→ℕ) (z:W) := run .sub (run .mul (beta q i z) (val q i g z)) (xi q i z)
noncomputable def entry := score (fun u=>pairFst (pairFst u)) idx (fun u=>idx (pairFst u))
noncomputable def winner := RationalWordExtremumFP.index true (fun u=>n (pairFst u)) entry
noncomputable def best := RationalWordExtremumFP.extreme true (fun u=>n (pairFst u)) entry
def β {n : ℕ} (y:Fin (n+n+1)→ℚ) (i:Fin n):=y (FaceRegions.weight n i).succ
def ζ {n : ℕ} (y:Fin (n+n+1)→ℚ) (i:Fin n):=y (FaceRegions.potential n i).succ
theorem fields {q:W→W} {i g:W→ℕ} (hq:q∈FP) (hi:UnaryFn i) (hg:UnaryFn g) :
    beta q i∈FP ∧ xi q i∈FP ∧ val q i g∈FP ∧ score q i g∈FP := by
  have f:=mem_FP_comp hq Cobham.fstBlock_mem_FP
  have v:=mem_FP_comp hq Cobham.sndBlock_mem_FP
  have hn:=(get_unary 0).comp f
  have b:=RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul (hi.add (UnaryFn.const 1))) v
  have x:=RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul ((hn.add hi).add (UnaryFn.const 1))) v
  have a:=ComparisonRawInput.entry_fp f hi hg
  exact ⟨b,x,a,run_mem_FP .sub (run_mem_FP .mul b a) x⟩
theorem maxima : UnaryFn winner ∧ best∈FP := by
  have f:=Cobham.fstBlock_mem_FP
  have ff:=mem_FP_comp f f
  have s:= (fields ff UnaryFn.index (UnaryFn.index.comp f)).2.2.2
  have n':=(get_unary 0).comp ff
  exact ⟨RationalWordExtremumFP.index_unary true n' s,RationalWordExtremumFP.extreme_fp true n' s⟩
theorem read {q:W→W} {i g:W→ℕ} (z:W) (a:DivisibleUniformRuntime.Input) (hm:0<a.table.m) (y:Fin (a.n+a.n+1)→ℚ)
    (j:Fin a.n) (t:Fin a.table.m) (hz:q z=state a y) (hi:i z=j) (hg:g z=t) :
    beta q i z=rat (β y j) ∧ xi q i z=rat (ζ y j) ∧ val q i g z=rat (a.table.values j t) ∧
    score q i g z=rat (β y j*a.table.values j t-ζ y j) := by
  have hraw : pairFst (q z)=ComparisonRawInput.raw a:=by simp [hz,state]
  have hy : pairSnd (q z)=block (encodeVector y):=by simp [hz,state]
  have hn : n (q z)=a.n:=by rw [n,hraw]; exact (ComparisonRawInput.dims a hm).1
  have get' (fn:W→ℕ) (j':Fin (a.n+a.n+1)) (h:fn z=3*j'.val) :
      RationalWordInputsFP.readAt fn (fun u=>pairSnd (q u)) z=rat (y j'):=by
    apply RationalWordInputsFP.readAt_agrees z _ _ _ hy h _ (FixedBlockWordSlices.vector_slice _ j')
    rw [encodeVector_length]; have := j'.isLt; omega
  have hb : beta q i z=rat (β y j):= get' _ (FaceRegions.weight a.n j).succ
    (by simp [hi,FaceRegions.weight])
  have hx : xi q i z=rat (ζ y j):=get' _ (FaceRegions.potential a.n j).succ
    (by simp [hi,hn,FaceRegions.potential,Nat.add_comm])
  have hv : val q i g z=rat (a.table.values j t):=by
    simpa only [val,hi,hg,ComparisonRawInput.extend,dif_pos j.isLt,dif_pos t.isLt] using
      ComparisonRawInput.entry_exact a hm (fun u=>pairFst (q u)) i g z hraw
  exact ⟨hb,hx,hv,by simp only [score,hb,hx,hv,run_rat,Op.eval]⟩
theorem maximizes (a:DivisibleUniformRuntime.Input) (hm:0<a.table.m) (y:Fin (a.n+a.n+1)→ℚ) (g:Fin a.table.m) :
    let z:=child (state a y) g
    ∃ i:Fin a.n, winner z=i.val ∧ best z=rat (β y i*a.table.values i g-ζ y i) ∧
    ∀ j,β y j*a.table.values j g-ζ y j≤β y i*a.table.values i g-ζ y i := by
  let z:=child (state a y) g
  have hn:n (pairFst z)=a.n:=by simp only [n,z,child,pairFst_pair,state,(ComparisonRawInput.dims a hm).1]
  have ev (j:Fin a.n) : entry (child z j)=rat (β y j*a.table.values j g-ζ y j):=by
    exact (read (q:=fun u=>pairFst (pairFst u)) (i:=idx) (g:=fun u=>idx (pairFst u)) (child z j) a hm y j g
      (by simp [z,child]) (by simp [idx,child]) (by simp [idx,z,child])).2.2.2
  exact RationalWordExtremumFP.correct true (k:=fun u=>n (pairFst u)) (entry:=entry) z hn a.positive
    (fun j=>β y j*a.table.values j g-ζ y j) ev
end FairDivision.FE.MixedManna.Interval.SampleRecipients
