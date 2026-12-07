import FairDivision.Computation.Optimization.Prices.FairnessResidual

/-!
# Stability of the FE fairness residual under value perturbation

Section 5 obtains a nearly fair allocation for perturbed values, then
returns to the original integer values. The comparison extrema are
1-Lipschitz in the entrywise perturbation size, while each bundle value
changes by at most `m·η`. This module records the resulting one-sided
`2(m+1)η` bound on every residual.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

private theorem min_le_min_add
    (a b c d δ : ℝ) (ha : a ≤ c + δ) (hb : b ≤ d + δ) :
    min a b ≤ min c d + δ := by
  by_cases hcd : c ≤ d
  · rw [min_eq_left hcd]
    exact (min_le_left _ _).trans ha
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hcd))]
    exact (min_le_right _ _).trans hb

private theorem max_le_max_add
    (a b c d δ : ℝ) (ha : a ≤ c + δ) (hb : b ≤ d + δ) :
    max a b ≤ max c d + δ := by
  by_cases hab : a ≤ b
  · rw [max_eq_right hab]
    linarith [le_max_right c d]
  · rw [max_eq_left (le_of_lt (lt_of_not_ge hab))]
    linarith [le_max_left c d]

private theorem inf_le_inf_add {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (f g : ι → ℝ) (δ : ℝ)
    (hfg : ∀ i ∈ S, f i ≤ g i + δ) :
    S.inf' hS f ≤ S.inf' hS g + δ := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hS g
  calc
    S.inf' hS f ≤ f i := Finset.inf'_le f hi
    _ ≤ g i + δ := hfg i hi
    _ = S.inf' hS g + δ := by rw [hmin]

private theorem sup_le_sup_add {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (f g : ι → ℝ) (δ : ℝ)
    (hfg : ∀ i ∈ S, f i ≤ g i + δ) :
    S.sup' hS f ≤ S.sup' hS g + δ := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hS f
  calc
    S.sup' hS f = f i := hmax
    _ ≤ g i + δ := hfg i hi
    _ ≤ S.sup' hS g + δ :=
      by linarith [Finset.le_sup' g hi]

private theorem additiveValue_le_perturbed {n m : ℕ}
    (v w : Fin n → Fin m → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ i g, |v i g - w i g| ≤ η)
    (i : Fin n) (B : Finset (Fin m)) :
    additiveValue v i B ≤ additiveValue w i B + (m : ℝ) * η := by
  have hsum : additiveValue v i B ≤
      additiveValue w i B + (B.card : ℝ) * η := by
    unfold additiveValue
    calc
      (∑ g ∈ B, v i g) ≤ ∑ g ∈ B, (w i g + η) := by
        apply Finset.sum_le_sum
        intro g _
        have h := (abs_le.mp (hclose i g)).2
        linarith
      _ = (∑ g ∈ B, w i g) + (B.card : ℝ) * η := by
        simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have hcard : (B.card : ℝ) ≤ m := by
    have hnat : B.card ≤ m := by simpa using Finset.card_le_univ B
    exact_mod_cast hnat
  nlinarith [mul_nonneg (sub_nonneg.mpr hcard) hη]

private theorem comparisonMin_le_perturbed {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u w : Fin m → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ g, |u g - w g| ≤ η)
    (A : BalancedAllocation n m) (i : Fin n) :
    comparisonMin hn hmn u A i ≤ comparisonMin hn hmn w A i + η := by
  unfold comparisonMin
  let X := bundle A.1 i
  have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  have hinf : X.inf' hX u ≤ X.inf' hX w + η :=
    inf_le_inf_add X hX u w η (fun g _ => by
      have h := (abs_le.mp (hclose g)).2
      linarith)
  dsimp only
  split_ifs with h
  · exact min_le_min_add _ _ _ _ _ hinf (by linarith)
  · exact hinf

private theorem comparisonMax_le_perturbed {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u w : Fin m → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ g, |u g - w g| ≤ η)
    (A : BalancedAllocation n m) (i : Fin n) :
    comparisonMax hn hmn u A i ≤ comparisonMax hn hmn w A i + η := by
  unfold comparisonMax
  let X := bundle A.1 i
  have hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  have hsup : X.sup' hX u ≤ X.sup' hX w + η :=
    sup_le_sup_add X hX u w η (fun g _ => by
      have h := (abs_le.mp (hclose g)).2
      linarith)
  dsimp only
  split_ifs with h
  · exact max_le_max_add _ _ _ _ _ hsup (by linarith)
  · exact hsup

/-- A perturbation of each singleton value by at most `η` changes each
fairness residual by at most `2(m+1)η` in one direction. -/
theorem fairnessResidual_le_perturbed {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v w : Fin n → Fin m → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hclose : ∀ i g, |v i g - w i g| ≤ η)
    (A : BalancedAllocation n m) (i j : Fin n) :
    fairnessResidual hn hmn v A i j ≤
      fairnessResidual hn hmn w A i j + 2 * ((m : ℝ) + 1) * η := by
  have hcloseRev : ∀ i g, |w i g - v i g| ≤ η := by
    intro i g
    simpa only [abs_sub_comm] using hclose i g
  have hown := additiveValue_le_perturbed w v η hη hcloseRev i (bundle A.1 i)
  have hother := additiveValue_le_perturbed v w η hη hclose i (bundle A.1 j)
  have hraw : rawEnvy v A.1 i j ≤ rawEnvy w A.1 i j + 2 * (m : ℝ) * η := by
    unfold rawEnvy
    linarith
  have hmin := comparisonMin_le_perturbed hn hmn (v i) (w i) η hη
    (hclose i) A i
  have hmax := comparisonMax_le_perturbed hn hmn (w i) (v i) η hη
    (hcloseRev i) A j
  unfold fairnessResidual
  apply min_le_min_add
  · nlinarith [hη]
  · nlinarith [hraw, hmin, hmax]

end FairDivision.FE
