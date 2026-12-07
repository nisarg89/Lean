import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.FoldedCompletePrices
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.PricePrecision

/-! The original manuscript's exact selected prices on a physical query, with precision chosen by the machine. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ManuscriptSelectedPrices
open FairDivision.Optimization Complexity RationalWordOpsFP Lax109476.RationalEncoding
abbrev W := List Bool
noncomputable def prices := FoldedCompletePrices.prices ∘ PricePrecision.raise
theorem prices_fp : prices∈FP := by
  exact mem_FP_comp (f:=PricePrecision.raise) (g:=FoldedCompletePrices.prices) PricePrecision.raise_fp FoldedCompletePrices.prices_fp
theorem prices_exact {n m : ℕ} (v : Fin n→Fin m→ℚ) (rho lam V : ℚ) (w : Fin n→ℚ)
    (hV : 0≤V) (hlam : 0<lam) (hweighted : ∀i g,|spernerRationalWeight n rho w i*v i g|≤V) :
    let M:=4*V+1
    let box:=dualFeasibleBox (fun i g=>(v i g:ℝ)) (fun i=>(spernerRationalWeight n rho w i:ℝ)) (M:ℝ)
    ∃ y : SpernerRationalQPPoint n m, Nonempty (SpernerRationalQPKKT v rho M lam w y) ∧
      prices (FoldedQueryWords.input 0 M lam rho w v)=block (encodeVector y.xi++encodeVector y.price) ∧
      ∀ z∈box,(∀s∈box,regularizedDualObjective (lam:ℝ) z ≤ regularizedDualObjective (lam:ℝ) s) →
        ((fun i=>(y.xi i:ℝ)),fun g=>(y.price g:ℝ))=z := by
  let M:=4*V+1
  obtain ⟨hn,hm,hv,hr,hM,hl,hw⟩:=PricePrecision.bounds M lam rho w v
  obtain ⟨y,cert,printed,unique⟩:=FoldedCompletePrices.prices_exact
    (FoldedQueryWords.input 0 M lam rho w v).length v rho lam V w hV hlam hweighted hn hm hv hr hM hl hw
  refine ⟨y,cert,?_,unique⟩
  unfold prices Function.comp
  rw [PricePrecision.correct]
  exact printed
end FairDivision.FE.MixedManna.ManuscriptSelectedPrices
