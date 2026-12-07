import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PriceKKTData
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPEdgeZeroing
import Lax109476Proofs.RamUniformSolver

/-! Feasibility and exact decoded output of the fixed-size LP for the interval QP's active rows. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PriceMaskLP
open Optimization Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open SpernerRecordedSlotLPEdgeZeroing Lax109476Proofs.RamUniformSolver

def weak {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (mask : SpernerQPRow n m → Bool) (p : PaddedKKTColumn (SpernerQPVar n m) (SpernerQPRow n m) → ℚ) :=
  PaddedKKTWeakSystem (spernerQPQuadratic lam) (PriceKKT.linear lo hi) spernerQPRowCoefficient
    (PriceKKT.rhs v rho M w) mask p

noncomputable def read {n m : ℕ} (u : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ) :=
  paddedKKTUnsplitPoint (LaxFiniteLP.fromFin (spernerQPPaddedKKTSplitFinEquiv n m) u)

noncomputable def tightMask {n m : ℕ} (v : Fin n → Fin m → ℚ) (rho M : ℚ) (w : Fin n → ℚ)
    (z : DualPoint n m) (r : SpernerQPRow n m) : Bool := by
  classical
  exact decide ((∑ j,(spernerQPRowCoefficient r j:ℝ)*spernerQPRealCandidate z j)=(PriceKKT.rhs v rho M w r:ℝ))

theorem feasible {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (hM : 0 ≤ M) (hl : 0 ≤ lam) (hle : lo ≤ hi) (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M)
    (opt : ∀ y ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M,
      regularized lo hi lam z ≤ regularized lo hi lam y) :
    ∃ u, PrimalFeasible (PriceKKTData.program v lo hi rho M lam w (tightMask v rho M w z)) u := by
  classical
  obtain ⟨I,y,u,hmask,hf,hn,hs,ht⟩ := PriceKKT.rational_certificate v lo hi rho M lam w hM hl hle z hz opt
  let mask := tightMask v rho M w z
  let mu (r : SpernerQPRow n m) : ℚ := if hr : r∈I then u ⟨r,hr⟩ else 0
  let p : PaddedKKTColumn (SpernerQPVar n m) (SpernerQPRow n m) → ℚ := Sum.elim y mu
  have hm (r) : mask r=true ↔ r∈I := by simpa [mask,tightMask] using (hmask r).symm
  have hp : weak v lo hi rho M lam w mask p := by
    apply (paddedKKTWeakSystem_iff _ _ _ _ _ p).2
    refine ⟨hf,?_,?_,?_,?_⟩
    · intro r
      by_cases h : r∈I
      · simpa [p,mu,h] using hn ⟨r,h⟩
      · simp [p,mu,h]
    · intro r h
      have hni : r∉I := fun hr => by simpa [h] using (hm r).2 hr
      simp [p,mu,hni]
    · intro j
      change spernerQPQuadratic lam j*y j + PriceKKT.linear lo hi j = ∑ r,spernerQPRowCoefficient r j*mu r
      rw [hs j]
      change (∑ a:I,spernerQPRowCoefficient a.1 j*u a) = ∑ r,spernerQPRowCoefficient r j*mu r
      have he : (∑ a:I,spernerQPRowCoefficient a.1 j*u a) = ∑ a:I,spernerQPRowCoefficient a.1 j*mu a.1 := by simp [mu]
      rw [he,Finset.sum_coe_sort I (fun r => spernerQPRowCoefficient r j*mu r)]
      apply Finset.sum_subset (Finset.subset_univ I)
      intro r _ hr
      simp [mu,hr]
    · intro r hr
      exact ht ⟨r,(hm r).1 hr⟩
  exact ⟨_,paddedKKTNonnegativeLP_encode _ _ _ _ _ _ mask p hp⟩

theorem solve_mask {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (mask : SpernerQPRow n m → Bool)
    (hf : ∃ u, PrimalFeasible (PriceKKTData.program v lo hi rho M lam w mask) u) :
    let P := PriceKKTData.program v lo hi rho M lam w mask
    ∃ x : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ, ∃ d : Fin (spernerQPPaddedKKTRowCount n m) → ℚ,
      solve (encodeProgram P)=encodeCertificate (.optimal x d) ∧ weak v lo hi rho M lam w mask (read x) := by
  let P := PriceKKTData.program v lo hi rho M lam w mask
  have hb : ∃ b, ∀ u, PrimalFeasible P u → primalValue P u ≤ b :=
    ⟨0,fun u _ => (paddedKKTNonnegativeLP_primalValue_zero _ _ _ _ _ _ mask u).le⟩
  obtain ⟨x,d,hread,hvalid⟩ := solveCertificate_optimal_of_rational_feasible_bounded solve correct P hf hb
  obtain ⟨c,hwords,_⟩ := correct _ _ P
  unfold solveCertificate at hread
  rw [hwords,Optimization.LaxCertificateDecoder.readCertificate_encode] at hread
  exact ⟨x,d,hwords.trans (congrArg encodeCertificate (Option.some.inj hread)),
    paddedKKTNonnegativeLP_decode _ _ _ _ _ _ mask x (optimalCertificate_maxBound P x d hvalid).1⟩

end FairDivision.FE.MixedManna.Interval.PriceMaskLP
