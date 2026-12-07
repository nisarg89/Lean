import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedQueryWords
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PreparedKKTWords
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.SignedKKTPriceWords

/-! The two real polynomial-time LP calls together emit the original unique boxed regularized price vector. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedCompletePrices
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization RationalWordOpsFP UniformLaxProgramFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates Lax109476Proofs.RationalArithmeticBounds
abbrev W := List Bool
noncomputable def second (z : W) := UniformLaxSolverFP.run (PreparedKKTWords.prepare (FoldedQueryWords.next z))
noncomputable def prices (z : W) := SignedKKTPriceWords.output (SignedKKTPriceWords.source (FoldedQueryWords.nOf z) (FoldedQueryWords.mOf z) (second z))
theorem prices_fp : prices∈FP := by
  have n := FoldedNativeInput.dimensions.1.comp Cobham.fstBlock_mem_FP
  have m := FoldedNativeInput.dimensions.2.1.comp Cobham.fstBlock_mem_FP
  have s : second∈FP := mem_FP_comp (mem_FP_comp FoldedQueryWords.next_fp PreparedKKTWords.prepare_fp) UniformLaxSolverFP.run_fp
  exact mem_FP_comp (Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP n.mem_FP m.mem_FP) s) SignedKKTPriceWords.output_fp

theorem prices_exact {n m : ℕ} (b : ℕ) (v : Fin n→Fin m→ℚ) (rho lam V : ℚ) (w : Fin n→ℚ)
    (hV : 0≤V) (hlam : 0<lam) (hweighted : ∀i g,|spernerRationalWeight n rho w i*v i g|≤V)
    (hn : n≤2^b) (hm : m≤2^b) (hv : ∀i g,Height (v i g) (2^b)) (hr : Height rho (2^b))
    (hM : Height (4*V+1) (2^b)) (hl : Height lam (2^b)) (hw : ∀i,Height (w i) (2^b)) :
    let M:=4*V+1
    let box:=dualFeasibleBox (fun i g=>(v i g:ℝ)) (fun i=>(spernerRationalWeight n rho w i:ℝ)) (M:ℝ)
    ∃ y : SpernerRationalQPPoint n m, Nonempty (SpernerRationalQPKKT v rho M lam w y) ∧
      prices (FoldedQueryWords.input b M lam rho w v)=block (encodeVector y.xi++encodeVector y.price) ∧
      ∀ z∈box,(∀s∈box,regularizedDualObjective (lam:ℝ) z ≤ regularizedDualObjective (lam:ℝ) s) →
        ((fun i=>(y.xi i:ℝ)),fun g=>(y.price g:ℝ))=z := by
  let M := 4*V+1
  let u := FoldedQueryWords.input b M lam rho w v
  obtain ⟨x,dx,first,z,dz,secondLP,_,y,⟨cert⟩,coords,_⟩ :=
    FoldedSelectedPrices.two_calls v rho lam V w hV hlam hweighted hn hm hv hr hM hl hw
  let q := FoldedSelectedWords.query (H:=2^b) v rho lam V w x
  have nxt : FoldedQueryWords.next u=block q.encode := FoldedQueryWords.next_exact _ _ _ _ _ _ x dx first
  have reply : second u=chunk (encodeCertificate (.optimal z dz)) := by
    unfold second
    rw [nxt,PreparedKKTWords.prepare_exact]
    exact (UniformLaxSolverFP.run_exact q.programWords).trans (congrArg chunk secondLP)
  have hn' : FoldedQueryWords.nOf u=n := by simp [FoldedQueryWords.nOf,u,FoldedQueryWords.input,FoldedNativeInput.agents,FoldedNativeInput.source]
  have hm' : FoldedQueryWords.mOf u=m := by simp [FoldedQueryWords.mOf,u,FoldedQueryWords.input,FoldedNativeInput.items,FoldedNativeInput.agents,FoldedNativeInput.tail,FoldedNativeInput.source]
  refine ⟨y,⟨cert⟩,?_,cert.eq_selected_real v rho M lam w y (by dsimp [M]; linarith) hlam⟩
  change SignedKKTPriceWords.output (SignedKKTPriceWords.source (FoldedQueryWords.nOf u) (FoldedQueryWords.mOf u) (second u))=_
  rw [hn',hm',reply,SignedKKTPriceWords.output_exact]
  have hxi : (fun i=>SignedKKTPriceWords.signed z (.xi i))=y.xi := funext fun i=>(coords (.xi i)).symm
  have hp : (fun g=>SignedKKTPriceWords.signed z (.price g))=y.price := funext fun g=>(coords (.price g)).symm
  rw [hxi,hp]
  rfl

end FairDivision.FE.MixedManna.FoldedCompletePrices
