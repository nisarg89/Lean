import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.VertexObservation
import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.SignedSelectedPrices

/-! Unconditional polynomial-time vertex observation using the two folded and exact KKT LP queries. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace FairDivision.FE.MixedManna.Interval.ActualVertexObservation
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
abbrev W := List Bool
noncomputable def colour := VertexObservation.colour SignedSelectedPrices.prices
noncomputable def owners := VertexObservation.owners SignedSelectedPrices.prices
theorem physical : UnaryFn colour ∧ owners∈FP := by
  exact VertexObservation.physical SignedSelectedPrices.prices_fp
theorem observed {n m : ℕ} (hn:0<n) (L H : ℕ) (hH:0<H) (hLH:L≤H) (ha:Admissible n m L H)
    (v:Fin n→Fin m→ℚ) (w:Fin n→ℚ) (V lam eta d:ℚ) (hV:0≤V) (hl:0<lam) (he:0≤eta) (hb:∀ i g,|w i*v i g|≤V) :
    let z:=VertexPacket.input L H V lam eta d w v
    ∃ t : DualPoint n m, ∃ A : Allocation n m, ∃ i : Fin n, owners z=allocationBits A ∧ colour z=i.val ∧
      VertexOptimal L H (toReal v) V lam eta (1/4) d (fun i=>(w i:ℝ)) t A i := by
  have hw : PriceKKT.selectedWeight 0 w=fun i=>(w i:ℝ):=by
    funext i; simp [PriceKKT.selectedWeight,spernerRationalWeight]
  obtain ⟨ξ,p,word,box,clamp,opt⟩:=SignedSelectedPrices.prices_correct v (L:ℚ) H 0 V lam w hV hl (by exact_mod_cast hLH)
    (fun i g=>by simpa [spernerRationalWeight] using hb i g)
  simp only [hw,Rat.cast_natCast] at box opt
  refine ⟨_,VertexObservation.observed hn L H hH hLH v w V lam eta d he (exists_integralFeasible hn L H ha)
    SignedSelectedPrices.prices ξ p word box ?_ opt⟩
  intro h i
  exact_mod_cast clamp (by exact_mod_cast h) i
end FairDivision.FE.MixedManna.Interval.ActualVertexObservation
