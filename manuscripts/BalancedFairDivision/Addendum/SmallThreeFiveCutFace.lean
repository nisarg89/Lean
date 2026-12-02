import BalancedFairDivision.Addendum.SmallThreeCutIncidence
import FairDivision.Cake.OrderedCutIncidence.Saturation
import FairDivision.Cake.OrderedCutIncidence.FiveInteriors
import BalancedFairDivision.Addendum.SmallThreeResidualMass

/-! The five-run geometry of a face with four partial items. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeFiveCutFace

open SmallThreeGridModel SmallThreeRoundingWeights FairDivision.Cake.OrderedCutIncidence
open SmallThreeCutIncidence FairDivision.Cake.OrderedCutIncidence.Saturation FairDivision.Cake.OrderedCutIncidence.FiveInteriors
open SmallThreeRoundingEncoding

structure FiveCutFace {m : ℕ} (hm : 0 < m) (F : GridFace m) where
  cuts : OrderedCuts m 5
  label : Fin 5 → Fin 3
  item : Fin 4 → Fin m
  increasing : StrictMono item
  occurrences : ∀ s, (Finset.univ.filter fun i => label i = s).card ≤ 2
  incidence : ∀ g, allowedAt hm F g = Supports cuts label g
  cut_iff : ∀ g, g ∈ partialItems hm F ↔ ∃ i, item i = g
  bounds : ∀ i, ((item i).val : ℝ) < cuts.coord i.castSucc.succ ∧
    cuts.coord i.castSucc.succ < ((item i).val : ℝ) + 1
  adjacent : ∀ i, allowedAt hm F (item i) = {label i.castSucc,label i.succ}

theorem exists_fiveCutFace {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (four : (partialItems hm F).card = 4) : Nonempty (FiveCutFace hm F) := by
  obtain ⟨cuts,label,_,counts,incidence⟩ := face_cut_representation_five hm F four
  have partial_support (g : Fin m) (hg : g ∈ partialItems hm F) :
      2 ≤ (Supports cuts label g).card := by
    rw [← incidence]
    exact (Finset.mem_filter.mp hg).2
  obtain ⟨items,increasing,inPartial,covers,bounds,adjacent⟩ :=
    saturated_cut_items cuts label (partialItems hm F) four partial_support
  exact ⟨⟨cuts,label,items,increasing,counts,incidence,
    fun g => ⟨covers g, fun ⟨i,eq⟩ => eq ▸ inPartial i⟩,bounds,
    fun i => (incidence (items i)).trans (adjacent i)⟩⟩

theorem frozenCore_five_interiors {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (word : FiveCutFace hm F) (cover : ∀ g, (allowedAt hm F g).Nonempty)
    (s : Fin 3) (g : Fin m) :
    g ∈ frozenCore cover s ↔ ∃ i, word.label i = s ∧ g ∈ fiveInterior word.item i := by
  classical
  rw [mem_frozenCore_iff]
  constructor
  · rintro ⟨whole,allowed⟩
    have outside (j : Fin 4) : g ≠ word.item j :=
      fun eq => whole ((word.cut_iff g).mpr ⟨j,eq.symm⟩)
    rw [word.incidence g] at allowed
    obtain ⟨i,hi,label⟩ := Finset.mem_image.mp allowed
    exact ⟨i,label,(hit_iff_interior word.cuts word.item word.bounds g outside i).mp
      (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i,label,home⟩
    have outside (j : Fin 4) : g ≠ word.item j := fun eq =>
      cut_outside_interior word.item word.increasing j i (eq ▸ home)
    refine ⟨fun bad => ?_,?_⟩
    · obtain ⟨j,eq⟩ := (word.cut_iff g).mp bad
      exact outside j eq.symm
    · rw [word.incidence g]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hit_iff_interior word.cuts word.item word.bounds g outside i).mpr home⟩,label⟩


end FairDivision.BF.Addendum.SmallThreeFiveCutFace
