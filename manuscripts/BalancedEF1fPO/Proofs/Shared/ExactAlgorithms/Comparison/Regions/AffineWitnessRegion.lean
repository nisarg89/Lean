import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.AffineWitnessBranches
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.ActiveSetKKT
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FlowDualCertificate

/-!
# Query-independent affine witness regions for computational KKM

A fixed KKT active set or fixed integral flow can be transported to other
rational query weights by retaining linear stationarity, tightness, dual
feasibility, and strong-duality equations. The coefficient forms are stored
before the query point is supplied. These predicates therefore describe
rational polyhedra in the query and auxiliary variables. Their soundness is
proved below; finding the witnesses and bounding their encodings are separate
algorithmic tasks.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Affine interpolation of two rational query vectors. -/
def rationalAffineMix {n : ℕ} (t : ℚ)
    (w v : Fin n → ℚ) : Fin n → ℚ :=
  fun i => t * w i + (1 - t) * v i

/-- An affine expression commutes with affine interpolation. -/
theorem RationalAffine.eval_mix {n : ℕ}
    (a : RationalAffine n) (t : ℚ) (w v : Fin n → ℚ) :
    a.eval (rationalAffineMix t w v) =
      t * a.eval w + (1 - t) * a.eval v := by
  calc
    a.eval (rationalAffineMix t w v) =
        a.constant + ∑ i : Fin n,
          (t * (a.coefficient i * w i) +
            (1 - t) * (a.coefficient i * v i)) := by
          simp only [RationalAffine.eval, rationalAffineMix]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = t * a.eval w + (1 - t) * a.eval v := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        RationalAffine.eval]
      ring

/-- A fixed rational row acts affinely on interpolated vectors. -/
theorem rationalLinearSum_mix {d : ℕ}
    (a : Fin d → ℚ) (t : ℚ) (x y : Fin d → ℚ) :
    (∑ i : Fin d, a i * rationalAffineMix t x y i) =
      t * (∑ i : Fin d, a i * x i) +
        (1 - t) * (∑ i : Fin d, a i * y i) := by
  calc
    (∑ i : Fin d, a i * rationalAffineMix t x y i) =
        ∑ i : Fin d,
          (t * (a i * x i) + (1 - t) * (a i * y i)) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [rationalAffineMix]
            ring
    _ = t * (∑ i : Fin d, a i * x i) +
          (1 - t) * (∑ i : Fin d, a i * y i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]

/-- A fixed active set and its auxiliary variables certify the regularized
quadratic optimum throughout this affine region. The forms `c` and `b` are
fixed independently of the queried `w`. -/
def ActiveSetAffineWitnessRegion {n d p k : ℕ}
    (Q : Fin d → ℚ) (c : Fin d → RationalAffine n)
    (A : Fin p → Fin d → ℚ) (b : Fin p → RationalAffine n)
    (active : Fin k → Fin p)
    (w : Fin n → ℚ) (y : Fin d → ℚ) (μ : Fin k → ℚ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧
  (∀ i, Q i * y i + (c i).eval w =
    ∑ s : Fin k, μ s * A (active s) i) ∧
  (∀ s, ∑ i : Fin d, A (active s) i * y i = (b (active s)).eval w) ∧
  (∀ r, (b r).eval w ≤ ∑ i : Fin d, A r i * y i)

/-- The active-set witness conditions are closed under rational convex
interpolation of the query, primal auxiliary, and KKT multipliers. -/
theorem activeSetAffineWitnessRegion_mix {n d p k : ℕ}
    (Q : Fin d → ℚ) (c : Fin d → RationalAffine n)
    (A : Fin p → Fin d → ℚ) (b : Fin p → RationalAffine n)
    (active : Fin k → Fin p)
    (w₀ w₁ : Fin n → ℚ) (y₀ y₁ : Fin d → ℚ)
    (μ₀ μ₁ : Fin k → ℚ) (t : ℚ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₀ : ActiveSetAffineWitnessRegion Q c A b active w₀ y₀ μ₀)
    (h₁ : ActiveSetAffineWitnessRegion Q c A b active w₁ y₁ μ₁) :
    ActiveSetAffineWitnessRegion Q c A b active
      (rationalAffineMix t w₀ w₁)
      (rationalAffineMix t y₀ y₁)
      (rationalAffineMix t μ₀ μ₁) := by
  rcases h₀ with ⟨hμ₀, hstat₀, hactive₀, hfeas₀⟩
  rcases h₁ with ⟨hμ₁, hstat₁, hactive₁, hfeas₁⟩
  have htcomp : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    change 0 ≤ t * μ₀ s + (1 - t) * μ₁ s
    exact add_nonneg (mul_nonneg ht0 (hμ₀ s))
      (mul_nonneg htcomp (hμ₁ s))
  · intro i
    have hleft :
        Q i * rationalAffineMix t y₀ y₁ i +
          (c i).eval (rationalAffineMix t w₀ w₁) =
        t * (Q i * y₀ i + (c i).eval w₀) +
          (1 - t) * (Q i * y₁ i + (c i).eval w₁) := by
      rw [RationalAffine.eval_mix]
      simp only [rationalAffineMix]
      ring
    have hright :
        (∑ s : Fin k, rationalAffineMix t μ₀ μ₁ s * A (active s) i) =
        t * (∑ s : Fin k, μ₀ s * A (active s) i) +
          (1 - t) * (∑ s : Fin k, μ₁ s * A (active s) i) := by
      calc
        _ = ∑ s : Fin k,
          (t * (μ₀ s * A (active s) i) +
            (1 - t) * (μ₁ s * A (active s) i)) := by
              apply Finset.sum_congr rfl
              intro s _
              simp only [rationalAffineMix]
              ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
    rw [hleft, hright, hstat₀ i, hstat₁ i]
  · intro s
    rw [rationalLinearSum_mix, RationalAffine.eval_mix,
      hactive₀ s, hactive₁ s]
  · intro r
    rw [RationalAffine.eval_mix, rationalLinearSum_mix]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hfeas₀ r) ht0)
      (mul_le_mul_of_nonneg_left (hfeas₁ r) htcomp)

/-- Every point in the fixed active-set region has the stored optimum. -/
theorem activeSetAffineWitnessRegion_optimal {n d p k : ℕ}
    (Q : Fin d → ℚ) (c : Fin d → RationalAffine n)
    (A : Fin p → Fin d → ℚ) (b : Fin p → RationalAffine n)
    (active : Fin k → Fin p)
    (w : Fin n → ℚ) (y : Fin d → ℚ) (μ : Fin k → ℚ)
    (hQ : ∀ i, 0 ≤ Q i)
    (hregion : ActiveSetAffineWitnessRegion Q c A b active w y μ) :
    ∀ x : Fin d → ℚ,
      (∀ r, (b r).eval w ≤ ∑ i : Fin d, A r i * x i) →
      diagonalQuadraticObjective Q (fun i => (c i).eval w) y ≤
        diagonalQuadraticObjective Q (fun i => (c i).eval w) x := by
  exact activeSetKKT_optimal Q (fun i => (c i).eval w) A
    (fun r => (b r).eval w) active y μ
    hQ hregion.1 hregion.2.1 hregion.2.2.1

/-- A fixed feasible flow and variable dual potentials certify maximum-cost
flow optimality throughout this affine region. The score forms are fixed
independently of the queried `w`. -/
def FlowAffineWitnessRegion {n nodes edges : ℕ}
    (T : Fin nodes → Fin edges → ℚ)
    (b : Fin nodes → ℚ) (cap hstar : Fin edges → ℚ)
    (score : Fin edges → RationalAffine n)
    (w : Fin n → ℚ) (π : Fin nodes → ℚ)
    (κ : Fin edges → ℚ) : Prop :=
  BoundedFlowFeasible T b cap hstar ∧
  (∀ a, 0 ≤ κ a) ∧
  (∀ a, (score a).eval w ≤
    (∑ v : Fin nodes, T v a * π v) + κ a) ∧
  (∑ v : Fin nodes, b v * π v) +
    (∑ a : Fin edges, cap a * κ a) =
      ∑ a : Fin edges, (score a).eval w * hstar a

/-- The fixed-flow dual region is closed under rational convex
interpolation of the query and dual variables. -/
theorem flowAffineWitnessRegion_mix {n nodes edges : ℕ}
    (T : Fin nodes → Fin edges → ℚ)
    (b : Fin nodes → ℚ) (cap hstar : Fin edges → ℚ)
    (score : Fin edges → RationalAffine n)
    (w₀ w₁ : Fin n → ℚ) (π₀ π₁ : Fin nodes → ℚ)
    (κ₀ κ₁ : Fin edges → ℚ) (t : ℚ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₀ : FlowAffineWitnessRegion T b cap hstar score w₀ π₀ κ₀)
    (h₁ : FlowAffineWitnessRegion T b cap hstar score w₁ π₁ κ₁) :
    FlowAffineWitnessRegion T b cap hstar score
      (rationalAffineMix t w₀ w₁)
      (rationalAffineMix t π₀ π₁)
      (rationalAffineMix t κ₀ κ₁) := by
  rcases h₀ with ⟨hflow, hκ₀, hdual₀, heq₀⟩
  rcases h₁ with ⟨_, hκ₁, hdual₁, heq₁⟩
  have htcomp : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨hflow, ?_, ?_, ?_⟩
  · intro a
    change 0 ≤ t * κ₀ a + (1 - t) * κ₁ a
    exact add_nonneg (mul_nonneg ht0 (hκ₀ a))
      (mul_nonneg htcomp (hκ₁ a))
  · intro a
    rw [RationalAffine.eval_mix,
      rationalLinearSum_mix (fun v => T v a) t π₀ π₁]
    change t * (score a).eval w₀ + (1 - t) * (score a).eval w₁ ≤
      (t * (∑ v : Fin nodes, T v a * π₀ v) +
        (1 - t) * (∑ v : Fin nodes, T v a * π₁ v)) +
        (t * κ₀ a + (1 - t) * κ₁ a)
    have hleft := mul_le_mul_of_nonneg_left (hdual₀ a) ht0
    have hright := mul_le_mul_of_nonneg_left (hdual₁ a) htcomp
    linarith
  · have hπ := rationalLinearSum_mix b t π₀ π₁
    have hκ := rationalLinearSum_mix cap t κ₀ κ₁
    have hscore :
        (∑ a : Fin edges,
          (score a).eval (rationalAffineMix t w₀ w₁) * hstar a) =
        t * (∑ a : Fin edges, (score a).eval w₀ * hstar a) +
          (1 - t) * (∑ a : Fin edges,
            (score a).eval w₁ * hstar a) := by
      calc
        _ = ∑ a : Fin edges,
          (t * ((score a).eval w₀ * hstar a) +
            (1 - t) * ((score a).eval w₁ * hstar a)) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [RationalAffine.eval_mix]
              ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
    rw [hπ, hκ, hscore]
    linear_combination t * heq₀ + (1 - t) * heq₁

/-- Every point in the fixed-flow region preserves optimality of the stored
flow for the affine edge scores at that query. -/
theorem flowAffineWitnessRegion_optimal {n nodes edges : ℕ}
    (T : Fin nodes → Fin edges → ℚ)
    (b : Fin nodes → ℚ) (cap hstar : Fin edges → ℚ)
    (score : Fin edges → RationalAffine n)
    (w : Fin n → ℚ) (π : Fin nodes → ℚ)
    (κ : Fin edges → ℚ)
    (hregion : FlowAffineWitnessRegion T b cap hstar score w π κ) :
    ∀ h : Fin edges → ℚ, BoundedFlowFeasible T b cap h →
      (∑ a : Fin edges, (score a).eval w * h a) ≤
        ∑ a : Fin edges, (score a).eval w * hstar a := by
  exact boundedFlow_dual_certificate T b cap
    (fun a => (score a).eval w) hstar π κ
    hregion.1 ⟨hregion.2.1, hregion.2.2.1⟩
    hregion.2.2.2

end FairDivision.FE
