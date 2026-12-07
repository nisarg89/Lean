import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PriceMaskLP
import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteDiagonalQPStrongGap

/-! Optimality against every real competitor for every decoded, two-slope masked KKT witness. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PriceMaskSound
open Optimization
abbrev Padded (n m : ℕ) := PaddedKKTColumn (SpernerQPVar n m) (SpernerQPRow n m) → ℚ

noncomputable def vector {n m : ℕ} (p : Padded n m) (j : SpernerQPVar n m) : ℝ := p (.inl j)

theorem optimal {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (mask : SpernerQPRow n m → Bool) (p : Padded n m) (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hle : lo ≤ hi)
    (hp : PriceMaskLP.weak v lo hi rho M lam w mask p) :
    let z := spernerQPRealVectorDual (vector p)
    z ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M ∧
      ∀ y ∈ dualFeasibleBox (Interval.toReal v) (PriceKKT.selectedWeight rho w) M,
        regularized lo hi lam z ≤ regularized lo hi lam y := by
  classical
  obtain ⟨hf,hm,hi0,hs,ht⟩ := (paddedKKTWeakSystem_iff _ _ _ _ mask p).1 hp
  let I : Finset (SpernerQPRow n m) := Finset.univ.filter (fun r => mask r=true)
  have mem (r) : r∈I ↔ mask r=true := by simp [I]
  have station (j : SpernerQPVar n m) : spernerQPQuadratic lam j * p (.inl j)+PriceKKT.linear lo hi j =
      ∑ r:I,p (.inr r.1)*spernerQPRowCoefficient r.1 j := by
    rw [hs j,Finset.sum_coe_sort I (fun r => p (.inr r)*spernerQPRowCoefficient r j)]
    simp only [mul_comm (p _) (spernerQPRowCoefficient _ j)]
    symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro r _ hn
    have hb : mask r=false := by cases h : mask r <;> simp_all [I]
    rw [hi0 r hb,mul_zero]
  have feasible : PriceKKT.Feasible v rho M w (vector p) := by
    intro r; dsimp only [vector]; exact_mod_cast hf r
  have ⟨hdual,hu⟩ := spernerQPRealVector_feasible_projection v rho M w _ feasible
  refine ⟨hdual,?_⟩
  intro y hy
  have hcan : PriceKKT.Feasible v rho M w (spernerQPRealCandidate y) := by
    intro r
    rw [←spernerQPRealRowValue_eq_matrix]
    exact spernerQPRealCandidate_feasible v rho M w hM y hy r
  have hQ (j : SpernerQPVar n m) : 0 ≤ (spernerQPQuadratic lam j:ℝ) := by
    cases j <;> simp [spernerQPQuadratic] <;> positivity
  have hop : PriceKKT.vectorValue lo hi lam (vector p) ≤ PriceKKT.vectorValue lo hi lam (spernerQPRealCandidate y) :=
    finiteDiagonalQuadratic_kkt_sufficient _ _
      (fun (r:I) j => (spernerQPRowCoefficient r.1 j:ℝ)) (fun (r:I) => (PriceKKT.rhs v rho M w r.1:ℝ))
      _ _ (fun (r:I) => (p (.inr r.1):ℝ)) hQ (fun r => by exact_mod_cast hm r.1)
      (fun j => by dsimp only [vector]; exact_mod_cast station j) (fun r => by dsimp only [vector]; exact_mod_cast ht r.1 ((mem r.1).1 r.2))
      (fun r => hcan r.1)
  have hr : 0 ≤ (hi:ℝ)-lo := sub_nonneg.mpr (by exact_mod_cast hle)
  have hsur := mul_nonneg hr (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sub_nonneg.mpr (hu i)))
  rw [PriceKKT.objective,PriceKKT.objective] at hop
  have hc : spernerQPRealVectorDual (spernerQPRealCandidate y)=y := by cases y; rfl
  rw [hc] at hop
  simp only [spernerQPRealCandidate,sub_self,Finset.sum_const_zero,mul_zero,add_zero] at hop
  exact (le_add_of_nonneg_right hsur).trans hop

theorem unique {n m : ℕ} (lo hi lam : ℝ) (hle : lo ≤ hi) (hlam : 0 < lam)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (M : ℝ) (x z : DualPoint n m)
    (hx : x∈dualFeasibleBox v w M) (hz : z∈dualFeasibleBox v w M)
    (opx : ∀ y∈dualFeasibleBox v w M, regularized lo hi lam x ≤ regularized lo hi lam y)
    (opz : ∀ y∈dualFeasibleBox v w M, regularized lo hi lam z ≤ regularized lo hi lam y) : x=z := by
  by_contra h
  have hmid : dualMidpoint x z ∈ dualFeasibleBox v w M := dualFeasibleBox_convex v w M hx hz
    (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  have hg := regularized_midpoint lo hi lam hle hlam.le x z
  have hp := mul_pos (show 0 < lam/4 by positivity) (dualQuadraticPenalty_pos_of_ne_zero _ (sub_ne_zero.mpr h))
  linarith only [opx _ hmid,opz _ hmid,hg,hp]

end FairDivision.FE.MixedManna.Interval.PriceMaskSound
