import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PriceModulus
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPActiveSlackClassification

/-! Quantitative recovery of the tight rows at the canonical two-slope minimizer. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PriceClassify
open Optimization

theorem close {n m : ℕ} (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) (lo hi lam M e : ℝ)
    (hle : lo ≤ hi) (hl : 0 < lam) (he : 0 ≤ e) (z x : DualPoint n m)
    (hz : z∈dualFeasibleBox v w M) (hx : x∈dualFeasibleBox v w M)
    (opt : ∀ y∈dualFeasibleBox v w M, regularized lo hi lam z ≤ regularized lo hi lam y)
    (hgap : regularized lo hi lam x-regularized lo hi lam z ≤ lam*e^2/2) :
    CoordinateClose e x z := by
  have hm : dualMidpoint x z ∈ dualFeasibleBox v w M := dualFeasibleBox_convex v w M hx hz
    (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  have hs := regularized_midpoint lo hi lam hle hl.le x z
  have hpen : lam*dualQuadraticPenalty (x-z) ≤ lam*e^2 := by linarith only [opt _ hm,hs,hgap]
  have pen := (mul_le_mul_iff_right₀ hl).mp hpen
  let d := x-z
  let A := ∑ i, (d.1 i)^2
  let B := ∑ g, (d.2 g)^2
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change A+B ≤ e^2 at pen
  have bounded {T : Type} [Fintype T] (f : T → ℝ) (h : (∑ i,(f i)^2) ≤ e^2) (j : T) : |f j| ≤ e := by
    apply (sq_le_sq₀ (abs_nonneg _) he).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (f i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans h
  constructor
  · intro i
    change |d.1 i| ≤ e
    exact bounded (T:=Fin n) (fun j => d.1 j) (show A ≤ e^2 by linarith only [hb,pen]) i
  · intro g
    change |d.2 g| ≤ e
    exact bounded (T:=Fin m) (fun j => d.2 j) (show B ≤ e^2 by linarith only [ha,pen]) g

def gap (D C : ℕ) : ℚ := 1/((D^2*C:ℕ):ℚ)^2

theorem detected {n m : ℕ} (v : Fin n → Fin m → ℚ) (rho M : ℚ) (w : Fin n → ℚ)
    (x y : SpernerRationalQPPoint n m) (D C : ℕ) (e : ℚ)
    (hD : 1 ≤ D) (hC : 1 ≤ C) (he : 0 ≤ e) (hsmall : 4*e < gap D C)
    (hy : SpernerQPMatrixFeasible v rho M w y) (hcan : ∀ i, y.positiveXi i=max (y.xi i) 0)
    (hden : ∀ j, (spernerQPVarValue y j).den ≤ D) (hb : ∀ r, ((spernerQPRhs v rho M r).eval w).den ≤ C)
    (hxi : ∀ i, |x.xi i-y.xi i| ≤ e) (hp : ∀ g, |x.price g-y.price g| ≤ e) :
    ∀ r, spernerQPPaddedDetectedMask v rho M w x D C r=true ↔ spernerQPRowValue r y=(spernerQPRhs v rho M r).eval w := by
  intro r
  have hu := spernerQPPositivePart_coordinates_close x y e hxi hcan
  have hc := spernerQPRowValue_close (spernerQPPositivePart x) y e he hxi hp hu r
  have hg := spernerQPRowSlack_zero_or_gap v rho M w y D C hD hC hy hden hb r
  simp only [spernerQPPaddedDetectedMask,spernerQPDetectedTightMask,Equiv.symm_apply_apply,decide_eq_true_eq]
  change spernerQPRowValue r (spernerQPPositivePart x) - _ ≤ gap D C / 2 ↔ _
  change _ = 0 ∨ gap D C ≤ _ at hg
  have ⟨h₁,h₂⟩ := abs_le.mp hc
  constructor
  · intro ht
    rcases hg with hz|hp
    · exact sub_eq_zero.mp hz
    · linarith only [hp,h₁,ht,hsmall]
  · intro h
    linarith only [h₂,h,hsmall]

end FairDivision.FE.MixedManna.Interval.PriceClassify
