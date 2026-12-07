import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.TwoPriceQueries
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SignedQueryWords
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SignedProgramWords
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.SignedKKTPriceWords
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareWords

/-! Compose the signed-quota two-LP price algorithm through the shared original-mask word preparer. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace FairDivision.FE.MixedManna.Interval.SignedPricePipeline
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates Lax109476Proofs.RationalArithmeticBounds
abbrev W := List Bool
def dims (z : W) := pair (List.replicate (SignedQueryWords.N z) true) (List.replicate (SignedQueryWords.M z) true)
noncomputable def second (build : W → W) (z : W) :=
  SignedProgramWords.solve (pair (dims z) (pair (pairSnd z) (build (SignedQueryWords.next z))))
noncomputable def run (build : W → W) (z : W) := SignedKKTPriceWords.output (pair (dims z) (second build z))

theorem run_fp {build : W → W} (hb : build ∈ FP) : run build ∈ FP := by
  have base : SignedQueryWords.base ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hdim : dims ∈ FP := mem_FP_pair (FoldedNativeInput.dimensions.1.comp base).mem_FP
    (FoldedNativeInput.dimensions.2.1.comp base).mem_FP
  have mask := mem_FP_comp SignedQueryWords.next_fp hb
  have sol : second build ∈ FP := mem_FP_comp (mem_FP_pair hdim (mem_FP_pair Cobham.sndBlock_mem_FP mask)) SignedProgramWords.solve_fp
  exact mem_FP_comp (mem_FP_pair hdim sol) SignedKKTPriceWords.output_fp
theorem run_correct (build : W → W)
    (hbuild : ∀ q : SpernerQPPaddedKKTQuery, build (block q.encode) = block q.programWords)
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho V lam : ℚ) (w : Fin n → ℚ) (b : ℕ)
    (hn : n ≤ 2^b) (hm : m ≤ 2^b) (hlo : Height lo (2^b)) (hhi : Height hi (2^b))
    (hv : ∀ i g, Height (v i g) (2^b)) (hr : Height rho (2^b)) (hM : Height (4*V+1) (2^b))
    (hl : Height lam (2^b)) (hw : ∀ i, Height (w i) (2^b)) (hV : 0 ≤ V) (hl0 : 0 < lam) (hle : lo ≤ hi)
    (hwv : ∀ i g, |spernerRationalWeight n rho w i*v i g| ≤ V) :
    ∃ (ξ : Fin n → ℚ) (p : Fin m → ℚ), run build (SignedQueryWords.input b lo hi (4*V+1) lam rho w v)=
      block (encodeVector ξ ++ encodeVector p) ∧
      let z : DualPoint n m := (fun i => (ξ i:ℝ),fun g => (p g:ℝ))
      z ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) (dualBoxRadiusAt V) ∧
      (lo=0 → ∀ i, 0 ≤ ξ i) ∧
      ∀ y ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) (dualBoxRadiusAt V),
        regularized lo hi lam z ≤ regularized lo hi lam y := by
  let M:=4*V+1
  let data:=SignedQueryWords.input b lo hi M lam rho w v
  let e:=SignedPriceParameters.workExp n m b
  let k:=FoldedPricePrecision.depth n m (2^e)
  let D:=PriceMaskBits.denCap (PriceKKTData.bitCap n m (2^b))
  let C:=4*(2^b)^6
  have hp:=SignedPriceParameters.agree n m b
  obtain ⟨a,d,ha,x,u,hx,hbox,hop⟩ := TwoPriceQueries.at_height v lo hi rho V lam w
    (2^b) (2^e) hp.2.1 hp.2.2 hn hm hlo hhi hv hr hM hl hw hV hl0 hle hwv
  let q:=SignedQueryWords.query b v rho M lam w a
  let mask:=spernerQPPaddedDetectedMask v rho M w (FoldedPriceProgram.unpack M a).original D C
  let P:=spernerQPPaddedKKTProgram v rho M lam w mask
  have next : SignedQueryWords.next data = block q.encode :=
    SignedQueryWords.next_exact b lo hi M lam rho w v a d ha
  have prepared : build (SignedQueryWords.next data)=block (encodeProgram P) := by rw [next]; exact hbuild q
  have dim : dims data=pair (List.replicate n true) (List.replicate m true) := by
    simp [dims,data,SignedQueryWords.N,SignedQueryWords.M,SignedQueryWords.base,SignedQueryWords.input,
      FoldedQueryWords.input,FoldedNativeInput.source,FoldedNativeInput.agents,FoldedNativeInput.items,FoldedNativeInput.tail]
  have quotas : pairSnd data=pair (rat lo) (rat hi) := by simp [data,SignedQueryWords.input]
  have rep : second build data=block (encodeCertificate (.optimal x u)) := by
    rw [second,dim,quotas,prepared]
    change SignedProgramWords.solve (SignedProgramWords.source n m lo hi P)=_
    exact (SignedProgramWords.solve_exact v lo hi rho M lam w mask).trans (congrArg block hx)
  let ξ:=fun i => SignedKKTPriceWords.signed x (.xi i)
  let p:=fun g => SignedKKTPriceWords.signed x (.price g)
  have wire : run build data=block (encodeVector ξ ++ encodeVector p) := by
    rw [run,dim,rep]
    exact SignedKKTPriceWords.output_exact x u
  let z : DualPoint n m := (fun i => (ξ i:ℝ),fun g => (p g:ℝ))
  let V₀:=Interval.toReal v
  let w₀:=PriceKKT.selectedWeight rho w
  have R : (M:ℝ)=dualBoxRadiusAt V := by simp [M,dualBoxRadiusAt]
  change z ∈ dualFeasibleBox V₀ w₀ M at hbox
  change ∀ y ∈ dualFeasibleBox V₀ w₀ M, regularized lo hi lam z ≤ regularized lo hi lam y at hop
  rw [R] at hbox hop
  refine ⟨ξ,p,wire,hbox,?_,hop⟩
  have vbound (i g) : |w₀ i*V₀ i g| ≤ (V:ℝ) := by
    change |(spernerRationalWeight n rho w i:ℝ)*(v i g:ℝ)|≤(V:ℝ)
    exact_mod_cast hwv i g
  obtain ⟨Z,_,hs⟩ := continuous_regularized_prices (Θ:=Unit) (lo:ℝ) hi (by exact_mod_cast hle) V₀
    (fun _ => w₀) (fun _ => continuous_const) V (by exact_mod_cast hV) (fun _ => vbound) lam (by exact_mod_cast hl0)
  have eq := PriceMaskSound.unique lo hi lam (by exact_mod_cast hle) (by exact_mod_cast hl0)
    V₀ w₀ (dualBoxRadiusAt V) z (Z ()) hbox (hs ()).1 hop (hs ()).2.2
  intro h0 i
  have hzero : (lo:ℝ)=0 := by exact_mod_cast h0
  have nonneg := (hs ()).2.1 hzero i
  rw [←eq] at nonneg
  change (0:ℝ)≤(ξ i:ℝ) at nonneg
  exact_mod_cast nonneg
end FairDivision.FE.MixedManna.Interval.SignedPricePipeline
