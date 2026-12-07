import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.PerturbationBits
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.NormalizedSeed
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Perturbation.KroneckerProfileWords

/-! Explicit native perturbation of the integer product-scaled profile at the addendum's own radius. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace FairDivision.FE.MixedManna.Interval.SparseIntervalProfile
open Lax109476Proofs.RationalSizeBounds
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
abbrev W := List Bool
def precision (n m t:ℕ):=101*(n+2)*(n+m+2*t+41)
def values {n m:ℕ} (v:Fin n→Fin m→ℤ) (t:ℕ) := KroneckerPerturbation.values v (4^(CoarseDyadicPerturbation.precision (precision n m t)))
noncomputable def emit (z:W) :=
  let q:=NormalizedSeed.data (pairFst z)
  KroneckerProfileWords.output (KroneckerProfileWords.source q (precision (get 0 q) (get 1 q) q.length) (pairSnd z))
theorem physical : emit∈FP := by
  let q (z : W) := NormalizedSeed.data (pairFst z)
  have table : NormalizedSeed.data ∈ FP :=
    mem_FP_comp (f:=SourceProfile.raw) (g:=ProductTableWords.output)
      SourceProfile.raw_fp ProductTableWords.physical.2
  have tableFP : q∈FP := mem_FP_comp (f:=pairFst) (g:=NormalizedSeed.data) Cobham.fstBlock_mem_FP table
  have n : UnaryFn (fun z => get 0 (q z)) := (get_unary 0).comp tableFP
  have m : UnaryFn (fun z => get 1 (q z)) := (get_unary 1).comp tableFP
  have t : UnaryFn (fun z => (q z).length) := UnaryFn.length tableFP
  have sc : UnaryFn (fun z => precision (get 0 (q z)) (get 1 (q z)) (q z).length) := by
    unfold precision
    exact ((UnaryFn.const 101).mul (n.add (UnaryFn.const 2))).mul
      (((n.add m).add ((UnaryFn.const 2).mul t)).add (UnaryFn.const 41))
  let request (z : W) := KroneckerProfileWords.source (q z)
    (precision (get 0 (q z)) (get 1 (q z)) (q z).length) (pairSnd z)
  have requestFP : request∈FP := by
    unfold request KroneckerProfileWords.source
    exact mem_FP_pair tableFP (mem_FP_pair (sc.replicate_mem_FP true) Cobham.sndBlock_mem_FP)
  change (KroneckerProfileWords.output ∘ request)∈FP
  exact mem_FP_comp (f:=request) (g:=KroneckerProfileWords.output) requestFP KroneckerProfileWords.output_fp
theorem generic {n m:ℕ} (hn:0<n) (hm:0 < m) (lo hi:ℤ) (had:Admissible n m lo hi)
    (v:Fin n→Fin m→ℤ) (t:ℕ) (hv:∀i g,(v i g).natAbs≤2^t) :
    (∃ A:Allocation n m,∃ w:Fin n→ℝ,Supported lo hi (toReal (values v t)) (integralFractional A) w ∧
      IntegralSolution lo hi (fun i g=>(v i g:ℝ)) A) ∧ ∀ w ξ:Fin n→ℝ,(∀i,0<w i) →
      (∑ g,((realMaximizingAgents (values v t) w ξ g).card-1))≤2*n := by
  let V:=2^t
  let s:=precision n m t
  let r:=IntegralPerturbation.radius n m V
  let q:=values v t
  have widths : n ≤ s ∧ V.size ≤ s ∧ r.den.size ≤ s := by
    let W := n+m+2*t+41
    have vsize : V.size ≤ 2*t+1 := by
      have h := size_pow_le 2 t
      rw [show (2:ℕ).size=2 by decide] at h
      change V.size ≤ t*2+1 at h
      omega
    have nm := (size_add_le n m).trans (Nat.add_le_add_right (Nat.add_le_add (size_le_self n) (size_le_self m)) 1)
    have nmv := size_add_le (n+m) V
    have nmv32 := size_add_le (n+m+V) 32
    rw [show Nat.size 32=6 by decide] at nmv32
    have E : (n+m+V+32).size ≤ W := by dsimp [W]; omega
    have D := IntegralPerturbation.radius_den_size n m V
    have product : W ≤ (n+2)*W := by
      simpa only [one_mul] using Nat.mul_le_mul_right W (show 1 ≤ n+2 by omega)
    have Wpos : 1 ≤ W := by dsimp [W]; omega
    have large : (n+2)*W ≤ s := by
      change (n+2)*W ≤ 101*(n+2)*W
      rw [mul_assoc]
      simpa only [one_mul] using Nat.mul_le_mul_right ((n+2)*W) (show 1 ≤ 101 by decide)
    have Wle := product.trans large
    refine ⟨(show n ≤ W by dsimp [W]; omega).trans Wle,
      (vsize.trans (show 2*t+1 ≤ W by dsimp [W]; omega)).trans Wle,?_⟩
    calc
      r.den.size ≤ 100*(n+2)*(n+m+V+32).size + 1 := D
      _ ≤ 100*(n+2)*W+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ E) _
      _ ≤ s := by
        change 100*(n+2)*W+1 ≤ 101*(n+2)*W
        nlinarith only [Wpos.trans product]
  obtain ⟨hr,h1,hf,he⟩:=IntegralPerturbation.radius_fits hn m V
  let anchor:Fin n:=⟨0,hn⟩
  obtain ⟨gen,close⟩:=CoarseDyadicPerturbation.data hm v hv anchor r hr s widths.1 widths.2.1 widths.2.2
  have diff (i g):|toReal q i g-(v i g:ℝ)|≤(r:ℝ):=by
    obtain ⟨pos,sm⟩:=close i g
    have h:|q i g-(v i g:ℚ)|≤r:=(abs_of_pos pos).le.trans sm.le
    change |(q i g:ℝ)-(v i g:ℝ)|≤(r:ℝ);exact_mod_cast h
  obtain ⟨A,w,_,_,hs,hit⟩:=perturbed_support_original hn lo hi had v V hv (toReal q) r (by exact_mod_cast hr.le) h1 diff hf he
  exact ⟨⟨A,w,hs,hit⟩,fun w ξ hw=>(real_argmax_extra_choices_le anchor q gen w ξ hw).trans (Nat.sub_le ..)⟩
theorem word (I:IntegralInput) (hm:0<I.m) (pad:W) (enough:(I.m+1)^I.n≤pad.length) :
    let t:=(ComparisonRawInput.raw (NormalizedSeed.a I)).length
    let v:=values (fixedAgentProductIntegerValues I.values) t
    emit (pair I.word pad)=ComparisonRawInput.raw (SourceProfile.input I.positive v) := by
  let a:=NormalizedSeed.a I
  let q:=ComparisonRawInput.raw a
  let t:=q.length
  have base:=SourceProfile.raw_exact I.positive I.values (I.lo:ℚ) (I.hi:ℚ)
  have data:NormalizedSeed.data I.word=q:=by
    rw [NormalizedSeed.data,Function.comp_apply,show SourceProfile.raw I.word=_ from base]
    exact (ProductTableWords.correct (NormalizedSeed.input I) hm).2
  have dim:=ComparisonRawInput.dims a hm
  let k:=precision I.n I.m t
  have e:=KroneckerProfileWords.output_exact a hm k pad enough
  simp only [emit,pairFst_pair,pairSnd_pair,data,show get 0 q=I.n from dim.1,show get 1 q=I.m from dim.2]
  apply e.trans
  change block ([I.n,I.m]++Lax109476Proofs.WordDecoding.encodeRows _) = block ([I.n,I.m]++Lax109476Proofs.WordDecoding.encodeRows _)
  congr 3
  funext i g
  change Fin I.n at i
  change Fin I.m at g
  change fixedAgentProductScaledValues I.values i g+(1/4:ℚ)^_=
    KroneckerPerturbation.values (fixedAgentProductIntegerValues I.values)
      (4^(CoarseDyadicPerturbation.precision k)) i g
  rw [CoarseDyadicPerturbation.value,fixedAgentProductScaledValues_eq_integer]
  rfl
end FairDivision.FE.MixedManna.Interval.SparseIntervalProfile
