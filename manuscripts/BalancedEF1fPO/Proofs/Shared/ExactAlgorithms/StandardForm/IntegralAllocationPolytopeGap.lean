import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceManuscriptGap
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PerturbationEfficiency
import Mathlib.Analysis.Convex.Combination

/-!
Manuscript L19/L20 for a finite convex hull of complete integral allocations.
The interpreting definition has no balancedness restriction. Candidate only.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- An integral allocation polytope is represented by finitely many complete
integral generators. Redundant generators are permitted. -/
def IsIntegralAllocationPolytope {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ)) : Prop :=
  ∃ c : ℕ, ∃ B : Fin c → Allocation n m,
    P = convexHull ℝ (Set.range (fun j => integralFractional (B j)))

/-- Fractional Pareto optimality inside the specified allocation polytope. -/
def IsFPOInAllocationPolytope {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ))
    (v : Fin n → Fin m → ℝ) (A : Allocation n m) : Prop :=
  integralFractional A ∈ P ∧
    ¬ ∃ x ∈ P,
      (∀ i, additiveValue v i (bundle A i) ≤ fractionalValue v x i) ∧
        ∃ i, additiveValue v i (bundle A i) < fractionalValue v x i

def integralAllocationMixture {n m c : ℕ}
    (B : Fin c → Allocation n m) (t : Fin c → ℝ) :
    Fin n → Fin m → ℝ :=
  ∑ j : Fin c, t j • integralFractional (B j)

theorem fractionalValue_integralAllocationMixture {n m c : ℕ}
    (v : Fin n → Fin m → ℝ) (B : Fin c → Allocation n m)
    (t : Fin c → ℝ) (i : Fin n) :
    fractionalValue v (integralAllocationMixture B t) i =
      ∑ j : Fin c, t j * additiveValue v i (bundle (B j) i) := by
  unfold fractionalValue integralAllocationMixture
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ g : Fin m, (∑ j : Fin c, t j * integralFractional (B j) i g) * v i g) =
        ∑ j : Fin c, t j * (∑ g : Fin m, integralFractional (B j) i g * v i g) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ j : Fin c, t j * additiveValue v i (bundle (B j) i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← fractionalValue_integral]
      rfl

theorem integralAllocationMixture_complete {n m c : ℕ}
    (B : Fin c → Allocation n m) (t : Fin c → ℝ)
    (ht : ∀ j, 0 ≤ t j) (hSum : ∑ j, t j = 1) :
    (∀ i g, 0 ≤ integralAllocationMixture B t i g) ∧
      ∀ g, ∑ i, integralAllocationMixture B t i g = 1 := by
  constructor
  · intro i g
    simp only [integralAllocationMixture, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (ht j) (integralFractional_nonneg (B j) i g))
  · intro g
    simp only [integralAllocationMixture, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, integralFractional_column, mul_one]
    exact hSum

theorem integralAllocationPolytope_convex {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ)) (hP : IsIntegralAllocationPolytope P) :
    Convex ℝ P := by
  obtain ⟨c, B, rfl⟩ := hP
  exact convex_convexHull ℝ _

/-- Every point of the polytope has an actual finite allocation decomposition. -/
theorem integralAllocationPolytope_decomposition {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ)) (hP : IsIntegralAllocationPolytope P)
    (x : Fin n → Fin m → ℝ) (hx : x ∈ P) :
    ∃ c : ℕ, ∃ B : Fin c → Allocation n m, ∃ t : Fin c → ℝ,
      (∀ j, integralFractional (B j) ∈ P) ∧ (∀ j, 0 ≤ t j) ∧
      (∑ j, t j) = 1 ∧ integralAllocationMixture B t = x := by
  classical
  obtain ⟨c₀, B₀, hHull⟩ := hP
  have hxHull : x ∈ convexHull ℝ (Set.range (fun j => integralFractional (B₀ j))) := by
    simpa only [hHull] using hx
  obtain ⟨ι, hι, w, z, hw, hSum, hz, hMix⟩ :=
    mem_convexHull_iff_exists_fintype.mp hxHull
  letI : Fintype ι := hι
  let idx : ι → Fin c₀ := fun j => Classical.choose (Set.mem_range.mp (hz j))
  have hidx (j : ι) : integralFractional (B₀ (idx j)) = z j :=
    Classical.choose_spec (Set.mem_range.mp (hz j))
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let B : Fin (Fintype.card ι) → Allocation n m := fun j => B₀ (idx (e j))
  let t : Fin (Fintype.card ι) → ℝ := fun j => w (e j)
  refine ⟨Fintype.card ι, B, t, ?_, (fun j => hw (e j)), ?_, ?_⟩
  · intro j
    rw [hHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self (idx (e j)))
  · exact (Equiv.sum_comp e w).trans hSum
  · change (∑ j, w (e j) • integralFractional (B₀ (idx (e j)))) = x
    simp_rw [hidx]
    exact (Equiv.sum_comp e (fun j => w j • z j)).trans hMix

theorem integralAllocationPolytope_complete {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ)) (hP : IsIntegralAllocationPolytope P)
    (x : Fin n → Fin m → ℝ) (hx : x ∈ P) :
    (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g = 1 := by
  obtain ⟨c, B, t, _, ht, hSum, hMix⟩ :=
    integralAllocationPolytope_decomposition P hP x hx
  simpa only [hMix] using integralAllocationMixture_complete B t ht hSum

/-- L19, first in the explicit strict-improvement form. -/
theorem exists_pareto_improvement_exact_gap {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ)) (hP : IsIntegralAllocationPolytope P)
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (A : Allocation n m) (hA : integralFractional A ∈ P)
    (x : Fin n → Fin m → ℝ) (hx : x ∈ P)
    (hDom : ∀ i, (integerUtility v A i : ℝ) ≤
      fractionalValue (fun i g => (v i g : ℝ)) x i)
    (hStrict : ∃ i, (integerUtility v A i : ℝ) <
      fractionalValue (fun i g => (v i g : ℝ)) x i) :
    ∃ y ∈ P,
      (∀ i, (integerUtility v A i : ℝ) ≤
        fractionalValue (fun i g => (v i g : ℝ)) y i) ∧
      (∃ i, (integerUtility v A i : ℝ) <
        fractionalValue (fun i g => (v i g : ℝ)) y i) ∧
      1 / (((n + 1).factorial : ℝ) * ((m : ℝ) * V + 1) ^ (n + 1)) ≤
        ∑ i, (fractionalValue (fun i g => (v i g : ℝ)) y i -
          (integerUtility v A i : ℝ)) := by
  classical
  obtain ⟨c, B, t, hB, ht, hSum, hMix⟩ :=
    integralAllocationPolytope_decomposition P hP x hx
  let u : Fin c → Fin n → ℤ := fun j i => integerUtility v (B j) i
  let base : Fin n → ℤ := integerUtility v A
  have hValue (i : Fin n) :
      fractionalValue (fun i g => (v i g : ℝ)) x i =
        ∑ j, t j * (u j i : ℝ) := by
    rw [← hMix, fractionalValue_integralAllocationMixture]
    simp only [u, integerUtility_cast_real]
  let z : Fin (c + n) → ℝ := Fin.addCases t
    (fun i => fractionalValue (fun i g => (v i g : ℝ)) x i - (base i : ℝ))
  have hz : ∀ j, 0 ≤ z j := by
    intro j
    induction j using Fin.addCases with
    | left j => simpa only [z, Fin.addCases_left] using ht j
    | right i =>
      simpa only [z, Fin.addCases_right, base] using sub_nonneg.mpr (hDom i)
  have hzEq : (((utilitySpaceMatrix u (fun _ => 0)).map (Int.castRingHom ℚ)).map
      (Rat.castHom ℝ)).mulVec z =
        fun i => ((utilitySpaceUncenteredRhs base i : ℚ) : ℝ) := by
    funext row
    induction row using Fin.addCases with
    | left i =>
      rw [utilitySpaceMatrix_real_gain_row]
      simp only [utilitySpaceUncenteredRhs, z, Fin.addCases_left,
        Fin.addCases_right, sub_zero, Rat.cast_intCast]
      simp_rw [mul_comm (↑(u _ i) : ℝ)]
      rw [← hValue i]
      ring
    | right last =>
      have hLast : Fin.natAdd n last = Fin.last n := by
        have hZero : last = (0 : Fin 1) := Subsingleton.elim _ _
        subst last
        apply Fin.ext
        rfl
      rw [hLast, utilitySpaceMatrix_real_normalization_row]
      have hLast' : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
        apply Fin.ext
        rfl
      simpa only [z, hLast', utilitySpaceUncenteredRhs, Fin.addCases_left,
        Fin.addCases_right, Int.cast_one, Rat.cast_one] using hSum
  have hzPos : 0 < ∑ j, (utilitySpaceCost j : ℝ) * z j := by
    rw [utilitySpaceCost_real_eq_sum_gains]
    apply Finset.sum_pos'
    · intro i _
      simpa only [z, Fin.addCases_right, base] using sub_nonneg.mpr (hDom i)
    · obtain ⟨i, hi⟩ := hStrict
      exact ⟨i, Finset.mem_univ i, by simpa only [z, Fin.addCases_right, base] using sub_pos.mpr hi⟩
  obtain ⟨q, hq, _, hGap⟩ := positive_utilitySpace_real_gain_ge_exact_paper
    u base V (fun j i => integerUtility_abs_le v V hv (B j) i)
    (integerUtility_abs_le v V hv A) z hz hzEq hzPos
  let s : Fin c → ℝ := fun j => (q (Fin.castAdd n j) : ℝ)
  have hs (j : Fin c) : 0 ≤ s j := by
    dsimp only [s]
    exact_mod_cast hq.1.1 (Fin.castAdd n j)
  have hNorm := congrFun hq.1.2 (Fin.last n)
  rw [utilitySpaceMatrix_normalization_row] at hNorm
  have hLast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    apply Fin.ext
    rfl
  have hsSum : (∑ j, s j) = 1 := by
    dsimp only [s]
    have hSumQ : (∑ j, q (Fin.castAdd n j)) = 1 := by
      simpa only [hLast, utilitySpaceUncenteredRhs, Fin.addCases_right, Int.cast_one] using hNorm
    exact_mod_cast hSumQ
  let y := integralAllocationMixture B s
  have hyP : y ∈ P := by
    have h := (integralAllocationPolytope_convex P hP).sum_mem
      (t := (Finset.univ : Finset (Fin c))) (w := s)
      (z := fun j => integralFractional (B j))
      (fun j _ => hs j) (by simpa using hsSum) (fun j _ => hB j)
    simpa only [y, integralAllocationMixture] using h
  have hGain (i : Fin n) :
      fractionalValue (fun i g => (v i g : ℝ)) y i - (base i : ℝ) =
        (q (Fin.natAdd c i) : ℝ) := by
    have hRow := congrFun hq.1.2 (Fin.castAdd 1 i)
    rw [utilitySpaceMatrix_gain_row] at hRow
    simp only [utilitySpaceUncenteredRhs, Fin.addCases_left, sub_zero] at hRow
    have hReal : (∑ j, (u j i : ℝ) * s j) - (q (Fin.natAdd c i) : ℝ) =
        (base i : ℝ) := by
      dsimp only [s]
      exact_mod_cast hRow
    have hValueY : fractionalValue (fun i g => (v i g : ℝ)) y i =
        ∑ j, s j * (u j i : ℝ) := by
      simpa only [y, u, integerUtility_cast_real] using
        fractionalValue_integralAllocationMixture (fun i g => (v i g : ℝ)) B s i
    rw [hValueY]
    simpa only [mul_comm] using (by linarith :
      (∑ j, (u j i : ℝ) * s j) - (base i : ℝ) = (q (Fin.natAdd c i) : ℝ))
  have hDomY (i : Fin n) : (base i : ℝ) ≤
      fractionalValue (fun i g => (v i g : ℝ)) y i := by
    have hNonneg : (0 : ℝ) ≤ (q (Fin.natAdd c i) : ℝ) := by
      exact_mod_cast hq.1.1 (Fin.natAdd c i)
    linarith [hGain i]
  have hGapReal : 1 / (((n + 1).factorial : ℝ) * ((m : ℝ) * V + 1) ^ (n + 1)) ≤
      ∑ i, (fractionalValue (fun i g => (v i g : ℝ)) y i - (base i : ℝ)) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hGap
    rw [utilitySpaceCost_eq_sum_gains] at h
    push_cast at h
    simpa only [hGain] using h
  have hPositive : 0 < 1 / (((n + 1).factorial : ℝ) * ((m : ℝ) * V + 1) ^ (n + 1)) := by
    positivity
  have hStrictY : ∃ i, (base i : ℝ) < fractionalValue (fun i g => (v i g : ℝ)) y i := by
    by_contra hNot
    push_neg at hNot
    have hNonpos : (∑ i, (fractionalValue (fun i g => (v i g : ℝ)) y i - (base i : ℝ))) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => sub_nonpos.mpr (hNot i))
    linarith
  exact ⟨y, hyP, hDomY, hStrictY, hGapReal⟩

/-- L19 with its literal not-fPO premise and exact denominator. -/
theorem integralAllocationPolytope_pareto_gap {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ)) (hP : IsIntegralAllocationPolytope P)
    (v : Fin n → Fin m → ℤ) (V : ℕ) (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (A : Allocation n m) (hA : integralFractional A ∈ P)
    (hNot : ¬ IsFPOInAllocationPolytope P (fun i g => (v i g : ℝ)) A) :
    ∃ y ∈ P,
      (∀ i, additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) ≤
        fractionalValue (fun i g => (v i g : ℝ)) y i) ∧
      (∃ i, additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) <
        fractionalValue (fun i g => (v i g : ℝ)) y i) ∧
      1 / (((n + 1).factorial : ℝ) * ((m : ℝ) * V + 1) ^ (n + 1)) ≤
        ∑ i, (fractionalValue (fun i g => (v i g : ℝ)) y i -
          additiveValue (fun i g => (v i g : ℝ)) i (bundle A i)) := by
  classical
  have hDom : ∃ x ∈ P,
      (∀ i, additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) ≤
        fractionalValue (fun i g => (v i g : ℝ)) x i) ∧
      ∃ i, additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) <
        fractionalValue (fun i g => (v i g : ℝ)) x i := by
    by_contra hNo
    exact hNot ⟨hA, hNo⟩
  obtain ⟨x, hx, hDom, hStrict⟩ := hDom
  obtain ⟨y, hy, hyDom, hyStrict, hyGap⟩ := exists_pareto_improvement_exact_gap
    P hP v V hv A hA x hx
    (fun i => by simpa only [integerUtility_cast_real] using hDom i)
    (by simpa only [integerUtility_cast_real] using hStrict)
  exact ⟨y, hy, by simpa only [integerUtility_cast_real] using hyDom,
    by simpa only [integerUtility_cast_real] using hyStrict,
    by simpa only [integerUtility_cast_real] using hyGap⟩

/-- L20: sufficiently small perturbations preserve fPO in the SAME arbitrary
integral allocation polytope, with the manuscript's exact denominator. -/
theorem integralAllocationPolytope_perturbation_preserves_fpo {n m : ℕ}
    (P : Set (Fin n → Fin m → ℝ)) (hP : IsIntegralAllocationPolytope P)
    (v : Fin n → Fin m → ℤ) (V : ℕ) (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℝ) (alpha : Fin n → ℝ)
    (A : Allocation n m) (hA : integralFractional A ∈ P)
    (rho eta : ℝ) (hEta : 0 ≤ eta) (hRho : 0 < rho)
    (hClose : ∀ i g, |w i g - (v i g : ℝ)| ≤ eta)
    (hAlpha : ∀ i, rho ≤ alpha i) (hSum : ∑ i, alpha i = 1)
    (hSmall : 2 * (m : ℝ) * eta <
      rho / (((n + 1).factorial : ℝ) * ((m : ℝ) * V + 1) ^ (n + 1)))
    (hMax : ∀ x ∈ P, weightedWelfare w alpha x ≤
      weightedWelfare w alpha (integralFractional A)) :
    IsFPOInAllocationPolytope P (fun i g => (v i g : ℝ)) A := by
  classical
  by_contra hNot
  obtain ⟨y, hy, hDom, _, hGap⟩ :=
    integralAllocationPolytope_pareto_gap P hP v V hv A hA hNot
  have hAlpha0 (i : Fin n) : 0 ≤ alpha i := hRho.le.trans (hAlpha i)
  have hAlpha1 (i : Fin n) : alpha i ≤ 1 := normalizedWeight_le_one alpha hAlpha0 hSum i
  obtain ⟨hy0, hyColumns⟩ := integralAllocationPolytope_complete P hP y hy
  have hY := weightedWelfare_perturb_abs_le (fun i g => (v i g : ℝ)) w alpha y eta
    hEta hClose hAlpha0 hAlpha1 hy0 hyColumns
  have hIntegral := weightedWelfare_perturb_abs_le (fun i g => (v i g : ℝ)) w alpha
    (integralFractional A) eta hEta hClose hAlpha0 hAlpha1
    (integralFractional_nonneg A) (integralFractional_column A)
  have hWeighted := weighted_gain_of_pareto_gain (fun i g => (v i g : ℝ)) alpha A y rho
    (1 / (((n + 1).factorial : ℝ) * ((m : ℝ) * V + 1) ^ (n + 1)))
    hRho.le hAlpha hDom hGap
  have hMaximum := hMax y hy
  have hYBounds := abs_le.mp hY
  have hIntegralBounds := abs_le.mp hIntegral
  have hSmall' : 2 * (m : ℝ) * eta < rho *
      (1 / (((n + 1).factorial : ℝ) * ((m : ℝ) * V + 1) ^ (n + 1))) := by
    simpa only [div_eq_mul_inv, one_mul] using hSmall
  linarith

end FairDivision.FE

#print axioms FairDivision.FE.integralAllocationPolytope_pareto_gap

#print axioms FairDivision.FE.integralAllocationPolytope_perturbation_preserves_fpo
