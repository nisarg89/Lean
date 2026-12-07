import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.Regularization
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRealVector
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTRealExistence
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTRealRational

/-! Exact active-face optimality conditions of the unaltered two-slope interval price objective. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PriceKKT
open Optimization

def linear {n m : ℕ} (lo hi : ℚ) : SpernerQPVar n m → ℚ
  | .xi _ => lo
  | .price _ => 1
  | .positiveXi _ => hi-lo

def rhs {n m : ℕ} (v : Fin n → Fin m → ℚ) (rho M : ℚ) (w : Fin n → ℚ) (r : SpernerQPRow n m) :=
  (spernerQPRhs v rho M r).eval w

def selectedWeight {n : ℕ} (rho : ℚ) (w : Fin n → ℚ) := fun i => (spernerRationalWeight n rho w i:ℝ)

def Feasible {n m : ℕ} (v : Fin n → Fin m → ℚ) (rho M : ℚ) (w : Fin n → ℚ) (z : SpernerQPVar n m → ℝ) :=
  ∀ r, (rhs v rho M w r:ℝ) ≤ ∑ j,(spernerQPRowCoefficient r j:ℝ)*z j

noncomputable def vectorValue {n m : ℕ} (lo hi lam : ℚ) (z : SpernerQPVar n m → ℝ) :=
  finiteDiagonalQuadraticObjective (fun j => (spernerQPQuadratic lam j:ℝ)) (fun j => (linear lo hi j:ℝ)) z

theorem objective {n m : ℕ} (lo hi lam : ℚ) (z : SpernerQPVar n m → ℝ) :
    vectorValue lo hi lam z = regularized lo hi lam (spernerQPRealVectorDual z) +
      ((hi:ℝ)-lo)*∑ i, (z (.positiveXi i)-max (z (.xi i)) 0) := by
  simp [vectorValue, finiteDiagonalQuadraticObjective, spernerQPVar_sum,
    spernerQPQuadratic, linear, spernerQPRealVectorDual, regularized, dualObjective,
    rowAllowance, dualQuadraticPenalty, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [show ∀ a : ℝ, 2 * (lam : ℝ) * a ^ 2 / 2 = (lam:ℝ)*a^2 by intro a; ring]
  simp only [← Finset.mul_sum]
  ring

theorem optimum_lift {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (hM : 0 ≤ M) (hle : lo ≤ hi) (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox (Interval.toReal v) (selectedWeight rho w) M)
    (opt : ∀ y ∈ dualFeasibleBox (Interval.toReal v) (selectedWeight rho w) M,
      regularized lo hi lam z ≤ regularized lo hi lam y) :
    Feasible v rho M w (spernerQPRealCandidate z) ∧ ∀ y, Feasible v rho M w y →
      vectorValue lo hi lam (spernerQPRealCandidate z) ≤ vectorValue lo hi lam y := by
  constructor
  · intro r
    rw [←spernerQPRealRowValue_eq_matrix]
    exact spernerQPRealCandidate_feasible v rho M w hM z hz r
  · intro y hy
    have ⟨hdual,hu⟩ := spernerQPRealVector_feasible_projection v rho M w y hy
    have hsur : 0 ≤ ∑ i, (y (.positiveXi i)-max (y (.xi i)) 0) :=
      Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hu i))
    have hrate : 0 ≤ (hi:ℝ)-lo := sub_nonneg.mpr (by exact_mod_cast hle)
    have hproj : spernerQPRealVectorDual (spernerQPRealCandidate z) = z := by cases z; rfl
    rw [objective,objective,hproj]
    simpa only [spernerQPRealCandidate,sub_self,Finset.sum_const_zero,mul_zero,add_zero] using
      (opt _ hdual).trans (le_add_of_nonneg_right (mul_nonneg hrate hsur))

/-- The mask consists of exactly the original rows tight at the canonical selected point. -/
theorem rational_certificate {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hle : lo ≤ hi) (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox (Interval.toReal v) (selectedWeight rho w) M)
    (opt : ∀ y ∈ dualFeasibleBox (Interval.toReal v) (selectedWeight rho w) M, regularized lo hi lam z ≤ regularized lo hi lam y) :
    ∃ (I : Finset (SpernerQPRow n m)) (y : SpernerQPVar n m → ℚ) (u : I → ℚ),
      (∀ r, r∈I ↔ (∑ j,(spernerQPRowCoefficient r j:ℝ)*spernerQPRealCandidate z j)=(rhs v rho M w r:ℝ)) ∧
      (∀ r, rhs v rho M w r ≤ ∑ j,spernerQPRowCoefficient r j*y j) ∧ (∀ a,0 ≤ u a) ∧
      (∀ j, spernerQPQuadratic lam j*y j+linear lo hi j = ∑ a : I,spernerQPRowCoefficient a.1 j*u a) ∧
      (∀ a : I, (∑ j,spernerQPRowCoefficient a.1 j*y j)=rhs v rho M w a.1) := by
  classical
  obtain ⟨hf,hop⟩ := optimum_lift v lo hi rho M lam w hM hle z hz opt
  have hq (j : SpernerQPVar n m) : 0 ≤ (spernerQPQuadratic lam j:ℝ) := by
    cases j <;> simp [spernerQPQuadratic] <;> positivity
  obtain ⟨I,u,hiI,hu,hstat⟩ := finite_diagonal_kkt_of_real_optimum
    (fun j => (spernerQPQuadratic lam j:ℝ)) (fun j => (linear lo hi j:ℝ)) (spernerQPRealCandidate z)
    (fun r j => (spernerQPRowCoefficient r j:ℝ)) (fun r => (rhs v rho M w r:ℝ)) hq hf hop
  obtain ⟨t,mu,ht,hm,hs,he⟩ := finiteKKT_rational_of_real (spernerQPQuadratic lam) (linear lo hi)
    spernerQPRowCoefficient (rhs v rho M w) I (spernerQPRealCandidate z) u hf hu
    (fun j => by simpa only [finiteDiagonalGradient,mul_comm] using hstat j)
    (fun r => (hiI r.1).mp r.2)
  exact ⟨I,t,mu,hiI,ht,hm,hs,he⟩

end FairDivision.FE.MixedManna.Interval.PriceKKT
