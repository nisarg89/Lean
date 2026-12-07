import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.GridPackets
import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.GridInputData
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.RelationFNP

/-! The physical point getter retains the original public source for final allocation verification. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace FairDivision.FE.MixedManna.Interval.PublicVertexBank
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP CRNT.Analysis.SpernerN
abbrev W := List Bool
noncomputable def frame (source:W) := pair source (pairSnd (GridPackets.frame (NormalizedSeed.make source)))
noncomputable def point (z:W) := GridPackets.packet (pair (NormalizedSeed.make (pairFst z)) (pairSnd z))
noncomputable def lab (col:W→ℕ) (z:W) := List.replicate (col (point z)) true
noncomputable def out (owners:W→W) (z:W) := owners (point z)
def Correct (col:W→ℕ) (owners:W→W) := ∀ {n m:ℕ} (hn:0<n) (L H:ℕ),0<H → L≤H → Admissible n m L H →
  ∀ (v:Fin n→Fin m→ℚ) (w:Fin n→ℚ) (V lam eta δ:ℚ),0≤V → 0<lam → 0≤eta → (∀i g,|w i*v i g|≤V) →
  let z:=VertexPacket.input L H V lam eta δ w v
  ∃ t:DualPoint n m,∃ A:Allocation n m,∃ i:Fin n,owners z=allocationBits A ∧ col z=i.val ∧
    VertexOptimal L H (toReal v) V lam eta (1/4) δ (fun j=>(w j:ℝ)) t A i
attribute [local irreducible] GridPackets.frame GridPackets.packet NormalizedSeed.make
theorem physical {col:W→ℕ} {owners:W→W} (hl:UnaryFn col) (ho:owners∈FP) :
    frame∈FP ∧ lab col∈FP ∧ out owners∈FP := by
  have prep : NormalizedSeed.make∈FP:=NormalizedSeed.make_fp
  have fs := Cobham.fstBlock_mem_FP
  have sn := Cobham.sndBlock_mem_FP
  have rawPair : (fun z:W=>pair (NormalizedSeed.make (pairFst z)) (pairSnd z))∈FP:=
    mem_FP_pair (mem_FP_comp (g:=NormalizedSeed.make) fs prep) sn
  have p:point∈FP:=mem_FP_comp (g:=GridPackets.packet) rawPair GridPackets.physical.2
  have f : (fun z:W=>GridPackets.frame (NormalizedSeed.make z))∈FP:=mem_FP_comp prep GridPackets.physical.1
  refine ⟨?_,?_,?_⟩
  · unfold frame;exact mem_FP_pair id_mem_FP (mem_FP_comp f sn)
  · unfold lab;exact (hl.comp p).mem_FP
  · unfold out;exact mem_FP_comp p ho
theorem legal {col:W→ℕ} {owners:W→W} (good:Correct col owners) {d m:ℕ} (hm:0 < m)
    (v:Fin (d+1)→Fin m→ℚ) (lo hi:ℤ) (had:Admissible (d+1) m lo hi) :
    let I : IntegralInput:=⟨d+1,m,Nat.succ_pos d,v,lo,hi,had⟩
    let N:=exactMesh (d+1) m (upperQuota m hi) (NormalizedSeed.V I)
    frame I.word=KuhnMeshFrame.pack I.word d N ∧ 0<N ∧ ∃ l:Pt d N→Fin (d+1),
      (∀p:Pt d N,0 < p.1 (l p)) ∧ (∀p:Pt d N,lab col (pair I.word (block (List.ofFn p.1)))=List.replicate (l p).val true) ∧
      ∀ c:Cell d N,(∀i,∃k,l (c.vertex k)=i) →
        ∃k,RelationFNP.inner (pair I.word (out owners (pair I.word (block (List.ofFn (c.vertex k).1))))) := by
  classical
  let n:=d+1
  let I:IntegralInput:=⟨d+1,m,Nat.succ_pos d,v,lo,hi,had⟩
  let H:=upperQuota m hi
  let L:=lowerQuota lo
  let V:=NormalizedSeed.V I
  let N:=exactMesh n m H V
  let scaled:=fixedAgentProductScaledValues v
  let Z:=fixedAgentProductIntegerValues v
  let rho:=floorRat n m V
  let lam:=lambdaRat n m V
  let eta:=etaRat n m H V
  let delta:=deltaRat n m V
  let key (p:Pt d N):=pair I.word (block (List.ofFn p.1))
  have norm : NormalizedSeed.make I.word=NormalizedSeed.X L H V scaled:=NormalizedSeed.exact_seed I hm
  obtain ⟨mesh,pack⟩:=GridPackets.spells L H V scaled
  have fr:frame I.word=KuhnMeshFrame.pack I.word d N:=by
    rw [frame,norm,mesh];simp [KuhnMeshFrame.pack,n,N]
  have act (p:Pt d N):point (key p)=VertexPacket.input L H V lam eta delta (BarycentricWords.weights rho p) scaled:=by
    rw [point,show pairFst (key p)=I.word by simp [key],show pairSnd (key p)=block (List.ofFn p.1) by simp [key],norm]
    exact pack p
  obtain ⟨hV,hZ⟩:=NormalizedSeed.integer_bound I
  obtain ⟨hH,hLH,_,had',_,_⟩:=clipped_quota_model (Nat.succ_pos d) hm lo hi had
  obtain ⟨hl,he,hb⟩:=GridInputData.query H V Z hZ
  have each (p:Pt d N) : ∃ t:DualPoint n m,∃ A:Allocation n m,∃ i:Fin n,
      out owners (key p)=allocationBits A ∧ col (point (key p))=i.val ∧
      VertexOptimal L H (toReal scaled) V lam eta (1/4) delta (fun j=>(BarycentricWords.weights rho p j:ℝ)) t A i:=by
    unfold out
    rw [act]
    exact good (Nat.succ_pos d) L H hH hLH had' scaled (BarycentricWords.weights rho p) V lam eta delta (by positivity) hl he
      (fun i g=>by simpa only [scaled,Z,fixedAgentProductScaledValues_eq_integer] using hb p i g)
  choose t A lab' own color opt using each
  obtain ⟨bd,cell⟩:=GridInputData.recovers hm lo hi had v V hV hZ t A lab' opt
  refine ⟨fr,Rat.pos _,lab',bd,fun p=>?_,fun c hc=>?_⟩
  · exact congrArg (fun k=>List.replicate k true) (color p)
  · obtain ⟨k,hit⟩:=cell c hc
    exact ⟨k,(RelationFNP.inner_correct I _).mpr ⟨A _,own _,hit⟩⟩
end FairDivision.FE.MixedManna.Interval.PublicVertexBank
