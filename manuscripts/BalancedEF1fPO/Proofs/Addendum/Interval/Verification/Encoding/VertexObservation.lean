import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.RankLabel
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexPacket
import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.ExactGrid

/-! A single physical vertex observation returns a score-maximizing allocation and its own colour. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.Interval.VertexObservation
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP Lax109476.RationalEncoding
abbrev W := List Bool
noncomputable def flow (prices : W→W) (z : W) := VertexPacket.ranked z (prices (VertexPacket.qp z))
noncomputable def colour (prices : W→W) (z : W) := RankLabel.label (pair (flow prices z) (VertexPacket.delta z))
noncomputable def owners (prices : W→W) := VertexAllocationOracle.ownerBits ∘ flow prices
theorem physical {prices : W→W} (h : prices∈FP) : UnaryFn (colour prices) ∧ owners prices∈FP := by
  have q:=VertexPacket.poly
  have f : flow prices∈FP:=q.2.2 id_mem_FP (mem_FP_comp q.1 h)
  exact ⟨RankLabel.label_unary.comp (mem_FP_pair f q.2.1),mem_FP_comp f VertexAllocationOracle.owner_fp⟩
attribute [local irreducible] VertexAllocationOracle.ownerBits RankLabel.label
theorem observed {n m : ℕ} (hn : 0<n) (L H : ℕ) (hH : 0<H) (hLH : L≤H)
    (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (V lam eta d : ℚ) (he : 0≤eta)
    (hf : ∃ A : Allocation n m,IntegralFeasible L H A) (prices : W→W)
    (ξ : Fin n → ℚ) (p : Fin m → ℚ)
    (reply : prices (SignedPriceInput.input L H (4*V+1) lam 0 w v)=block (encodeVector ξ++encodeVector p))
    (box : (fun i=>(ξ i:ℝ),fun g=>(p g:ℝ))∈dualFeasibleBox (toReal v) (fun i=>(w i:ℝ)) (dualBoxRadiusAt V))
    (clamp : (L:ℝ)=0 → ∀i,0≤(ξ i:ℝ))
    (opt : ∀ y∈dualFeasibleBox (toReal v) (fun i=>(w i:ℝ)) (dualBoxRadiusAt V),
      regularized L H lam (fun i=>(ξ i:ℝ),fun g=>(p g:ℝ))≤regularized L H lam y) :
    let z:=VertexPacket.input L H V lam eta d w v
    ∃ A : Allocation n m, ∃ i : Fin n, owners prices z=allocationBits A ∧ colour prices z=i.val ∧
      VertexOptimal L H (toReal v) V lam eta (1/4) d (fun i=>(w i:ℝ)) (fun i=>(ξ i:ℝ),fun g=>(p g:ℝ)) A i := by
  cases H with
  | zero=>omega
  | succ r=>
    let z:=VertexPacket.input L (r+1) V lam eta d w v
    obtain ⟨eq,eqd,eqr⟩:=VertexPacket.exact_queries L (r+1) V lam eta d w ξ v p
    have fl : flow prices z=VertexInputs.input L (r+1) v w p eta := by
      rw [flow,show VertexPacket.qp z=_ from eq,reply]; exact eqr
    obtain ⟨A,i,ho,hc,hf',hb,hm⟩:=RankLabel.result hn L r hLH v w p eta d he hf
    refine ⟨A,i,?_,?_,box,clamp,opt,hf',hb,hm⟩
    · unfold owners Function.comp
      exact (congrArg VertexAllocationOracle.ownerBits fl).trans ho
    · unfold colour
      exact (congrArg RankLabel.label (congrArg₂ pair fl eqd)).trans hc
end FairDivision.FE.MixedManna.Interval.VertexObservation
