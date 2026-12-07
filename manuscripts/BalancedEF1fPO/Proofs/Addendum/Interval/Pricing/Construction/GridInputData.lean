import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.NormalizedSeed
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.BarycentricWords
import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.ExactGrid

/-! Exact rational hypotheses for every physical price query and original-instance recovery. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.GridInputData
open FairDivision.Optimization CRNT.Analysis.SpernerN
theorem query {d m:ℕ} (H V:ℕ) (v:Fin (d+1)→Fin m→ℤ) (hv:∀i g,(v i g).natAbs≤V) :
    let n:=d+1
    let N:=exactMesh n m H V
    0<lambdaRat n m V ∧ 0≤etaRat n m H V ∧ ∀ (p:Pt d N) i g,|BarycentricWords.weights (floorRat n m V) p i*(v i g:ℚ)|≤V := by
  let n:=d+1
  let N:=exactMesh n m H V
  let r:=floorRat n m V
  let δ:=deltaRat n m V
  have hn:0<n:=Nat.succ_pos _
  obtain ⟨hd,hsmall,_,_⟩:=exact_precision hn m V
  have hdq:0<δ:=by exact_mod_cast hd
  have hrw:(r:ℝ)=supportFloor n m V (1/4):=by simp [r,floorRat,supportFloor]
  obtain ⟨hr,hr1,_⟩:=supportFloor_margin (m:=m) hn V (1/4) δ (by positivity) (by norm_num) hd.le (hsmall.trans (min_le_right _ _))
  rw [←hrw] at hr hr1
  change 0<lambdaRat n m V ∧ 0≤etaRat n m H V ∧ _
  have la:0<lambdaRat n m V:=div_pos hdq (by positivity)
  have et:0<etaRat n m H V:=div_pos hdq (by positivity)
  refine ⟨la,et.le,?_⟩
  intro p i g
  let w:=vertexWeights (r:ℝ) p
  have ws : w∈stdSimplex ℝ (Fin n):=(shifted_weight_simplex (r:ℝ) hr.le hr1.le (latticeWeight (show 0<N from Rat.pos _) p)).1
  have h:=simplex_coordinate_bounds ⟨w,ws⟩ i
  have uq:0≤BarycentricWords.weights r p i ∧ BarycentricWords.weights r p i≤1:=by
    change 0≤vertexWeights (r:ℝ) p i ∧ vertexWeights (r:ℝ) p i≤1 at h
    rw [←BarycentricWords.real] at h
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have va:|(v i g:ℚ)|≤(V:ℚ):=by exact_mod_cast (by simpa using Int.ofNat_le.mpr (hv i g) : |v i g|≤(V:ℤ))
  rw [abs_mul,abs_of_nonneg uq.1]
  exact (mul_le_mul_of_nonneg_left va uq.1).trans (by simpa using mul_le_mul_of_nonneg_right uq.2 (show 0≤(V:ℚ) by positivity))
theorem recovers {d m:ℕ} (hm : 0 < m) (lo hi:ℤ) (had:Admissible (d+1) m lo hi)
    (v:Fin (d+1)→Fin m→ℚ) (V:ℕ) (hV:1≤V) (hv:∀i g,(fixedAgentProductIntegerValues v i g).natAbs≤V) :
    let n:=d+1
    let L:=lowerQuota lo
    let H:=upperQuota m hi
    let N:=exactMesh n m H V
    ∀ (z:Pt d N→DualPoint n m) (A:Pt d N→Allocation n m) (col:Pt d N→Fin n),
    (∀ p,VertexOptimal L H (toReal (fixedAgentProductScaledValues v)) V (lambdaRat n m V) (etaRat n m H V) (1/4)
      (deltaRat n m V) (fun i=>(BarycentricWords.weights (floorRat n m V) p i:ℝ)) (z p) (A p) (col p)) →
    (∀ p:Pt d N,0 < p.1 (col p)) ∧ ∀ (c:Cell d N),(∀i,∃k,col (c.vertex k)=i) →
      ∃k,IntegralSolution lo hi (toReal v) (A (c.vertex k)) := by
  dsimp only
  intro z A col ok
  obtain ⟨hH,hLH,_,had',_,_⟩:=clipped_quota_model (Nat.succ_pos d) hm lo hi had
  have val : toReal (fixedAgentProductScaledValues v)=(fun i g=>(fixedAgentProductIntegerValues v i g:ℝ)):=by
    funext i g; simp [toReal,fixedAgentProductScaledValues_eq_integer]
  have wt (p : Pt d (exactMesh (d+1) m (upperQuota m hi) V)) :
      (fun i=>(BarycentricWords.weights (floorRat (d+1) m V) p i:ℝ))=vertexWeights (floorRat (d+1) m V) p:=by
    funext i; exact BarycentricWords.real .. 
  obtain ⟨boundary,_,extract⟩:=exact_grid_certificate _ _ V hH hLH hV had' (fixedAgentProductIntegerValues v) hv z A col
    (fun p=>by simpa only [val,wt] using ok p)
  refine ⟨boundary,?_⟩
  intro c hc
  obtain ⟨k,hk⟩:=extract c hc
  exact ⟨k,(NormalizedSeed.solution lo hi v _).mp ((clipped_solution_iff (Nat.succ_pos d) hm lo hi had _ _).mpr hk)⟩
end FairDivision.FE.MixedManna.Interval.GridInputData
