import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.SignedPriceInput
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PreparedKKTWords

/-! Polynomial-time computation of the exact signed-quota regularized prices from the source bits. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SignedSelectedPrices
open FairDivision.Optimization Complexity RationalWordOpsFP
open Lax109476.RationalEncoding

noncomputable def prices := SignedPricePipeline.run PreparedKKTWords.prepare ∘ SignedPriceInput.setPrecision

theorem prices_fp : prices ∈ FP := by
  exact mem_FP_comp SignedPriceInput.setPrecision_fp (SignedPricePipeline.run_fp PreparedKKTWords.prepare_fp)

theorem prices_correct {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho V lam : ℚ) (w : Fin n → ℚ)
    (hV : 0 ≤ V) (hl0 : 0 < lam) (hle : lo ≤ hi)
    (hwv : ∀ i g, |spernerRationalWeight n rho w i*v i g| ≤ V) :
    ∃ (ξ : Fin n → ℚ) (p : Fin m → ℚ), prices (SignedPriceInput.input lo hi (4*V+1) lam rho w v)=
      block (encodeVector ξ ++ encodeVector p) ∧
      let z : DualPoint n m := (fun i => (ξ i:ℝ),fun g => (p g:ℝ))
      z ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) (dualBoxRadiusAt V) ∧
      (lo=0 → ∀ i, 0 ≤ ξ i) ∧
      ∀ y ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) (dualBoxRadiusAt V),
        regularized lo hi lam z ≤ regularized lo hi lam y := by
  let M:=4*V+1
  let z:=SignedPriceInput.input lo hi M lam rho w v
  obtain ⟨hn,hm,hlo,hhi,hM,hl,hr,hw,hv⟩:=SignedPriceInput.bounds lo hi M lam rho w v
  have h:=SignedPricePipeline.run_correct PreparedKKTWords.prepare PreparedKKTWords.prepare_exact
    v lo hi rho V lam w z.length hn hm hlo hhi hv hr hM hl hw hV hl0 hle hwv
  simpa only [prices, Function.comp_apply, SignedPriceInput.setPrecision_input, M, z] using h

end FairDivision.FE.MixedManna.Interval.SignedSelectedPrices
