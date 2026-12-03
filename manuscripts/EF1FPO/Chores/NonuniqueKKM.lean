import FairDivision.ChoreMarkets

/-! Appendix C: a stable example of nonunique KKM weights for chores. -/

set_option autoImplicit false

open FairDivision FairDivision.ChoreMarkets Filter
open scoped BigOperators

namespace EF1FPO.Chores

noncomputable def exampleCosts : Costs 2 3 := ![![10, 1, 1], ![1, 1, 10]]

def leftAllocation : Allocation 2 3 := ![1, 0, 0]

def rightAllocation : Allocation 2 3 := ![1, 1, 0]

noncomputable def balancingWeight (d : Costs 2 3) (A : Allocation 2 3) : Weights 2 :=
  let c₀ := additiveValue d 0 (bundle A 0)
  let c₁ := additiveValue d 1 (bundle A 1)
  ![c₁ / (c₀ + c₁), c₀ / (c₀ + c₁)]

def HasTwoKKMPoints (d : Costs 2 3) (wLeft wRight : Weights 2) : Prop :=
  wLeft ≠ wRight ∧
    IsKKMPoint d wLeft ∧ IsKKMPoint d wRight ∧
    IsUniqueSupported d wLeft leftAllocation ∧ IsUniqueSupported d wRight rightAllocation

def IsForestForPositiveWeights (d : Costs 2 3) : Prop :=
  ∀ w : Weights 2, (∀ i, 0 < w i) → (mbbGraph d w).IsAcyclic

def shrink (τ : ℝ) (y : Weights 2) : Weights 2 :=
  fun i => τ + (1 - 2 * τ) * y i

private theorem balancingWeight_kkm (d : Costs 2 3) (A : Allocation 2 3)
    (h₀ : 0 < additiveValue d 0 (bundle A 0))
    (h₁ : 0 < additiveValue d 1 (bundle A 1))
    (hA : IsSupported d (balancingWeight d A) A) :
    IsKKMPoint d (balancingWeight d A) := by
  let c₀ := additiveValue d 0 (bundle A 0)
  let c₁ := additiveValue d 1 (bundle A 1)
  have hs : 0 < c₀ + c₁ := add_pos h₀ h₁
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact div_pos h₁ hs
    · exact div_pos h₀ hs
  · rw [Fin.sum_univ_two]
    change c₁ / (c₀ + c₁) + c₀ / (c₀ + c₁) = 1
    rw [← add_div, div_eq_one_iff_eq hs.ne', add_comm]
  · intro i
    refine ⟨A, (isSupported_iff_isMinimizer d _ A).1 hA, ?_⟩
    have heq : spending d (balancingWeight d A) A 0 =
        spending d (balancingWeight d A) A 1 := by
      rw [spending_eq_weighted_bundleCost d _ A hA, spending_eq_weighted_bundleCost d _ A hA]
      change c₁ / (c₀ + c₁) * c₀ = c₀ / (c₀ + c₁) * c₁
      ring
    intro j
    fin_cases i <;> fin_cases j <;> simp_all

private theorem example_balancingWeights :
    balancingWeight exampleCosts leftAllocation = ![1 / 3, 2 / 3] ∧
    balancingWeight exampleCosts rightAllocation = ![2 / 3, 1 / 3] := by
  have l₀ : bundle leftAllocation 0 = {1, 2} := by decide
  have l₁ : bundle leftAllocation 1 = {0} := by decide
  have r₀ : bundle rightAllocation 0 = {2} := by decide
  have r₁ : bundle rightAllocation 1 = {0, 1} := by decide
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [balancingWeight, additiveValue, exampleCosts, l₀, l₁, r₀, r₁, Finset.sum_insert]

/-- All six costs may vary independently, and the KKM points vary with them. -/
theorem two_kkm_points_perturbation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : Costs 2 3, (∀ i g, |d i g - exampleCosts i g| < ε) →
      IsPositive d ∧
      HasTwoKKMPoints d (balancingWeight d leftAllocation) (balancingWeight d rightAllocation) ∧
      IsForestForPositiveWeights d ∧
      (∀ i, 1 / 40 < balancingWeight d leftAllocation i) ∧
      (∀ i, 1 / 40 < balancingWeight d rightAllocation i) := by
  classical
  have positiveAtBase : IsPositive exampleCosts := by
    intro i g
    fin_cases i <;> fin_cases g <;> norm_num [exampleCosts]
  have coordinate (i : Fin 2) (g : Fin 3) :
      ContinuousAt (fun d : Costs 2 3 => d i g) exampleCosts := by
    exact (continuous_apply_apply i g).continuousAt
  have positiveNear : ∀ᶠ d in nhds exampleCosts, IsPositive d := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro g
    exact continuousAt_const.eventually_lt (coordinate i g) (positiveAtBase i g)
  have costContinuous (A : Allocation 2 3) (i : Fin 2) :
      ContinuousAt (fun d : Costs 2 3 => additiveValue d i (bundle A i)) exampleCosts := by
    exact (continuous_finsetSum (bundle A i) (fun g _ => continuous_apply_apply i g)).continuousAt
  have bundlePositive (d : Costs 2 3) (hd : IsPositive d) (A : Allocation 2 3)
      (hA : ∀ i, (bundle A i).Nonempty) (i : Fin 2) :
      0 < additiveValue d i (bundle A i) :=
    Finset.sum_pos (fun g _ => hd i g) (hA i)
  have leftNonempty (i : Fin 2) : (bundle leftAllocation i).Nonempty := by
    fin_cases i <;> decide
  have rightNonempty (i : Fin 2) : (bundle rightAllocation i).Nonempty := by
    fin_cases i <;> decide
  have weightContinuous (A : Allocation 2 3) (hA : ∀ i, (bundle A i).Nonempty)
      (i : Fin 2) :
      ContinuousAt (fun d : Costs 2 3 => balancingWeight d A i) exampleCosts := by
    have h₀ := costContinuous A 0
    have h₁ := costContinuous A 1
    have hden : additiveValue exampleCosts 0 (bundle A 0)
        + additiveValue exampleCosts 1 (bundle A 1) ≠ 0 :=
      (add_pos (bundlePositive _ positiveAtBase A hA 0)
        (bundlePositive _ positiveAtBase A hA 1)).ne'
    fin_cases i
    · exact h₁.div (h₀.add h₁) hden
    · exact h₀.div (h₀.add h₁) hden
  have strictNear (A : Allocation 2 3) (hA : ∀ i, (bundle A i).Nonempty)
      (hbase : ∀ g j, j ≠ A g →
        bid exampleCosts (balancingWeight exampleCosts A) (A g) g <
          bid exampleCosts (balancingWeight exampleCosts A) j g) :
      ∀ᶠ d in nhds exampleCosts, ∀ g j, j ≠ A g →
        bid d (balancingWeight d A) (A g) g < bid d (balancingWeight d A) j g := by
    apply Filter.eventually_all.mpr
    intro g
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : j = A g
    · exact Filter.Eventually.of_forall (fun _ hn => (hn h).elim)
    · exact (((weightContinuous A hA (A g)).mul (coordinate (A g) g)).eventually_lt
        ((weightContinuous A hA j).mul (coordinate j g)) (hbase g j h)).mono (fun _ hlt _ => hlt)
  have leftStrict := strictNear leftAllocation leftNonempty (by
    rw [example_balancingWeights.1]
    intro g j h
    fin_cases g <;> fin_cases j <;> norm_num [leftAllocation] at h <;>
      norm_num [leftAllocation, exampleCosts, bid])
  have rightStrict := strictNear rightAllocation rightNonempty (by
    rw [example_balancingWeights.2]
    intro g j h
    fin_cases g <;> fin_cases j <;> norm_num [rightAllocation] at h <;>
      norm_num [rightAllocation, exampleCosts, bid])
  have separateNear : ∀ᶠ d in nhds exampleCosts,
      balancingWeight d leftAllocation 0 < balancingWeight d rightAllocation 0 :=
    (weightContinuous leftAllocation leftNonempty 0).eventually_lt
      (weightContinuous rightAllocation rightNonempty 0) (by
        rw [example_balancingWeights.1, example_balancingWeights.2]
        norm_num)
  have thresholdContinuous (g : Fin 3) :
      ContinuousAt (fun d : Costs 2 3 => d 1 g / d 0 g) exampleCosts :=
    (coordinate 1 g).div (coordinate 0 g) (positiveAtBase 0 g).ne'
  have thresholdsNear : ∀ᶠ d in nhds exampleCosts,
      Function.Injective (fun g => d 1 g / d 0 g) := by
    have distinct : ∀ᶠ d in nhds exampleCosts, ∀ g h : Fin 3,
        g ≠ h → d 1 g / d 0 g ≠ d 1 h / d 0 h := by
      apply Filter.eventually_all.mpr
      intro g
      apply Filter.eventually_all.mpr
      intro h
      by_cases he : g = h
      · exact Filter.Eventually.of_forall (fun _ hne => (hne he).elim)
      · have hbase : exampleCosts 1 g / exampleCosts 0 g ≠
            exampleCosts 1 h / exampleCosts 0 h := by
          fin_cases g <;> fin_cases h <;> norm_num at he <;> norm_num [exampleCosts]
        have hdiff := ((thresholdContinuous g).sub (thresholdContinuous h)).eventually_ne
          (sub_ne_zero.mpr hbase)
        exact hdiff.mono (fun _ ht _ => sub_ne_zero.mp ht)
    exact distinct.mono (fun _ hd _ _ heq => by
      by_contra hn
      exact hd _ _ hn heq)
  have boundedNear (A : Allocation 2 3) (hA : ∀ i, (bundle A i).Nonempty)
      (hbase : ∀ i, 1 / 40 < balancingWeight exampleCosts A i) :
      ∀ᶠ d in nhds exampleCosts, ∀ i, 1 / 40 < balancingWeight d A i :=
    Filter.eventually_all.mpr (fun i =>
      continuousAt_const.eventually_lt (weightContinuous A hA i) (hbase i))
  have leftBound := boundedNear leftAllocation leftNonempty (by
    rw [example_balancingWeights.1]
    intro i
    fin_cases i <;> norm_num)
  have rightBound := boundedNear rightAllocation rightNonempty (by
    rw [example_balancingWeights.2]
    intro i
    fin_cases i <;> norm_num)
  have near := positiveNear.and (leftStrict.and (rightStrict.and (separateNear.and
    (thresholdsNear.and (leftBound.and rightBound)))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ε, hε, ?_⟩
  intro d hd
  have hmem : d ∈ Metric.ball exampleCosts ε := (dist_pi_lt_iff hε).2 (fun i =>
    (dist_pi_lt_iff hε).2 (fun g => by simpa [Real.dist_eq] using hd i g))
  obtain ⟨hpos, hleft, hright, hsep, hthreshold, hlBound, hrBound⟩ := hball hmem
  have hL := isUniqueSupported_of_strict d _ leftAllocation hleft
  have hR := isUniqueSupported_of_strict d _ rightAllocation hright
  refine ⟨hpos, ⟨?_, ?_, ?_, hL, hR⟩, ?_, hlBound, hrBound⟩
  · intro he
    exact (ne_of_lt hsep) (congrFun he 0)
  · exact balancingWeight_kkm d _ (bundlePositive d hpos _ leftNonempty 0)
      (bundlePositive d hpos _ leftNonempty 1) hL.1
  · exact balancingWeight_kkm d _ (bundlePositive d hpos _ rightNonempty 0)
      (bundlePositive d hpos _ rightNonempty 1) hR.1
  · exact fun w hw => mbbGraph_acyclic_of_injective_threshold d w hpos hw hthreshold

/-- The two exact weights and allocations in Appendix C. -/
theorem two_kkm_points :
    IsPositive exampleCosts ∧
      HasTwoKKMPoints exampleCosts ![1 / 3, 2 / 3] ![2 / 3, 1 / 3] ∧
      IsForestForPositiveWeights exampleCosts := by
  obtain ⟨ε, hε, h⟩ := two_kkm_points_perturbation
  have hbase := h exampleCosts (fun _ _ => by simpa using hε)
  rw [example_balancingWeights.1, example_balancingWeights.2] at hbase
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1⟩

/-- For any fixed shrinkage below the example's bound, the two points remain
interior in the shrunken coordinates on an open neighborhood of the example. -/
theorem two_kkm_points_shrunken (τ : ℝ) (hτ : 0 < τ) (hτmax : τ < 1 / 40) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : Costs 2 3, (∀ i g, |d i g - exampleCosts i g| < ε) →
      ∃ yLeft yRight : Weights 2,
        IsPositiveSimplex yLeft ∧ IsPositiveSimplex yRight ∧ yLeft ≠ yRight ∧
        HasTwoKKMPoints d (shrink τ yLeft) (shrink τ yRight) ∧
        IsForestForPositiveWeights d := by
  obtain ⟨ε, hε, h⟩ := two_kkm_points_perturbation
  refine ⟨ε, hε, ?_⟩
  intro d hd
  obtain ⟨_, hKKM, hforest, hLeft, hRight⟩ := h d hd
  have hden : 0 < 1 - 2 * τ := by linarith
  let preimage (w : Weights 2) : Weights 2 := fun i => (w i - τ) / (1 - 2 * τ)
  have shrink_preimage (w : Weights 2) : shrink τ (preimage w) = w := by
    funext i
    dsimp [shrink, preimage]
    rw [mul_comm (1 - 2 * τ), div_mul_cancel₀ _ hden.ne']
    ring
  have positive_preimage (w : Weights 2) (hw : IsPositiveSimplex w)
      (hBound : ∀ i, 1 / 40 < w i) : IsPositiveSimplex (preimage w) := by
    refine ⟨fun i => div_pos (sub_pos.mpr (hτmax.trans (hBound i))) hden, ?_⟩
    have hsum := hw.2
    rw [Fin.sum_univ_two] at hsum ⊢
    change (w 0 - τ) / (1 - 2 * τ) + (w 1 - τ) / (1 - 2 * τ) = 1
    rw [← add_div, div_eq_one_iff_eq hden.ne']
    linarith
  let wL := balancingWeight d leftAllocation
  let wR := balancingWeight d rightAllocation
  refine ⟨preimage wL, preimage wR, positive_preimage wL hKKM.2.1.1 hLeft,
    positive_preimage wR hKKM.2.2.1.1 hRight, ?_, ?_, hforest⟩
  · intro hEq
    apply hKKM.1
    simpa only [shrink_preimage] using congrArg (shrink τ) hEq
  · simpa only [shrink_preimage] using hKKM

end EF1FPO.Chores
