import BalancedFairDivision.Addendum.SmallThreeCutRepresentation

/-! The exact incidence bounds and row coverage for grid-face rounding. -/

set_option autoImplicit false
open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeCutIncidence

open SmallThreeGridModel SmallThreeRoundingWeights SmallThreeRoundingMasks
open FairDivision.Cake.OrderedCutIncidence SmallThreeCutRepresentation

private theorem partial_support {m k : ℕ} {hm : 0 < m} {F : GridFace m}
    {cuts : OrderedCuts m k} {label : Fin k → Fin 3}
    (incidence : ∀ g, allowedAt hm F g = Supports cuts label g) :
    ∀ g ∈ partialItems hm F, 2 ≤ (Supports cuts label g).card := by
  intro g hg
  rw [← incidence]
  exact (Finset.mem_filter.mp hg).2

private theorem partial_le_cuts {m k : ℕ} {hm : 0 < m} {F : GridFace m}
    {cuts : OrderedCuts m k} {label : Fin k → Fin 3}
    (incidence : ∀ g, allowedAt hm F g = Supports cuts label g) :
    (partialItems hm F).card ≤ ∑ g ∈ partialItems hm F, (CutsInItem cuts g).card := by
  have perItem (g : Fin m) (hg : g ∈ partialItems hm F) : 1 ≤ (CutsInItem cuts g).card := by
    have enoughSupport := partial_support incidence g hg
    have bound := support_card_le_cut_card cuts label g
    omega
  simpa using Finset.sum_le_sum (s := partialItems hm F) (f := fun _ => (1 : ℕ)) perItem

theorem roundingFace_cutBounds {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    (∀ g, (allowedAt hm F g).Nonempty) ∧ (partialItems hm F).card ≤ 4 ∧
      (∑ g ∈ partialItems hm F, (allowedAt hm F g).card) ≤ (partialItems hm F).card + 4 := by
  obtain ⟨k,cuts,label,low,high,_,incidence⟩ := face_cut_representation hm F
  obtain ⟨⟨A,good⟩,_⟩ := roundingFace_geometry hm F
  have cutBound := cut_budget (by omega : 1 ≤ k) cuts (partialItems hm F)
  have partialBound := (partial_le_cuts incidence).trans cutBound
  have each (g : Fin m) (_ : g ∈ partialItems hm F) :
      (allowedAt hm F g).card ≤ (CutsInItem cuts g).card + 1 := by
    rw [incidence]
    exact support_card_le_cut_card cuts label g
  have sumBound := Finset.sum_le_sum each
  have ones : (∑ _ ∈ partialItems hm F, (1 : ℕ)) = (partialItems hm F).card := by simp
  rw [Finset.sum_add_distrib, ones] at sumBound
  exact ⟨fun g => ⟨A g, good.2 g⟩, by omega, by omega⟩

theorem face_cut_representation_five {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (four : (partialItems hm F).card = 4) :
    ∃ (cuts : OrderedCuts m 5) (label : Fin 5 → Fin 3), Function.Surjective label ∧
      (∀ s, (Finset.univ.filter fun i => label i = s).card ≤ 2) ∧
      ∀ g, allowedAt hm F g = Supports cuts label g := by
  obtain ⟨k,cuts,label,low,high,surj,counts,incidence⟩ := face_cut_representation_full hm F
  have cutBound := cut_budget (by omega : 1 ≤ k) cuts (partialItems hm F)
  have partialBound := (partial_le_cuts incidence).trans cutBound
  have exactFive : k = 5 := by omega
  subst k
  exact ⟨cuts,label,surj,counts,incidence⟩

theorem roundingFace_allRows_partial {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hfour : (partialItems hm F).card = 4) :
    ∀ s : Fin 3, ∃ g ∈ partialItems hm F, s ∈ allowedAt hm F g := by
  classical
  obtain ⟨cuts,label,surj,_,incidence⟩ := face_cut_representation_five hm F hfour
  intro s
  obtain ⟨i,found⟩ := surj s
  obtain ⟨g,hg,hit⟩ := every_run_touches_partial (by decide) cuts label (partialItems hm F)
    hfour (partial_support incidence) i
  refine ⟨g,hg,?_⟩
  rw [incidence]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,found⟩


end FairDivision.BF.Addendum.SmallThreeCutIncidence
