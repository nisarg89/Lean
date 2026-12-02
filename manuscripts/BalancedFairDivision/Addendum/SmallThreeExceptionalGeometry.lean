import BalancedFairDivision.Addendum.SmallThreePreparedCone
import BalancedFairDivision.Addendum.SmallThreeSquareRounding
import BalancedFairDivision.Addendum.SmallThreeConeAdapter
import Batteries.Tactic.OpenPrivate

/-! The exceptional rounding face is coned by an exact two-interval allocation. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeExceptionalGeometry

open FairDivision SmallThreeGridModel SmallThreeRoundingWeights SmallThreeRoundingEncoding
open SmallThreeCutIncidence SmallThreeExceptionalPattern SmallThreeExceptionalOwners
open SmallThreePreparedCone SmallThreeSquareRounding SmallThreeConeAdapter
open ThreeAgentExceptionalCone

open private mem_place from BalancedFairDivision.Addendum.ThreeAgentExceptionalCone

private theorem squares_from_preparation {m : ℕ} {hm : 0 < m} {F : GridFace m}
    {cover : ∀ g, (allowedAt hm F g).Nonempty} {P : ExceptionalPattern cover}
    (D : PreparedCone P) (divisible : m % 3 = 0)
    (B : Allocation 3 m) (rounds : RoundsFace hm F B) :
    ∃ outer inner : Fin 2, ∀ s,
      bundle B (D.position s) = place D.data (squareOwner outer inner) s := by
  classical
  obtain ⟨outer,inner,assigned⟩ := rounding_cut_owners P D.position
    D.center_position D.outer_position D.middle_position divisible rounds
  have endpointWhole : D.data.item (Fin.last 4) ∉ partialItems hm F :=
    ((mem_frozenCore_iff _ _ _).mp D.endpoint_core).1
  have endpointOwner : B (D.data.item (Fin.last 4)) = P.outer :=
    (owner_whole_iff cover rounds endpointWhole P.outer).mpr D.endpoint_core
  have specialOwner (j : Fin 5) :
      B (D.data.item j) = D.position (squareOwner outer inner j) := by
    induction j using Fin.lastCases with
    | last =>
      have final : squareOwner outer inner (Fin.last 4) = 1 := by
        simp only [squareOwner, show Fin.last 4 = (4 : Fin 5) by decide, true_or, ite_true]
      rw [final, D.outer_position]
      exact endpointOwner
    | cast i =>
      rw [D.cut_item]
      exact assigned i
  refine ⟨outer,inner,fun s => ?_⟩
  ext g
  simp only [bundle,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [mem_place]
  by_cases listed : ∃ j, D.data.item j = g
  · obtain ⟨j,rfl⟩ := listed
    have separate := D.data.separate s j
    rw [specialOwner]
    constructor
    · intro own
      exact Or.inr ⟨j,D.position.injective own,rfl⟩
    · rintro (core | ⟨i,hi,eq⟩)
      · exact (separate core).elim
      · have same : i = j := D.data.item.injective eq
        subst i
        rw [hi]
  · have notPartial : g ∉ partialItems hm F := by
      intro part
      obtain ⟨i,eq⟩ := (P.runs.cut_iff g).mp part
      exact listed ⟨(cutOrder.symm i).castSucc, by
        rw [D.cut_item, cutOrder.apply_symm_apply, eq]⟩
    have endDifferent : g ≠ D.data.item (Fin.last 4) := fun eq => listed ⟨Fin.last 4,eq.symm⟩
    rw [owner_whole_iff cover rounds notPartial]
    constructor
    · intro mem
      exact Or.inl (by rw [D.frozen]; exact Finset.mem_erase.mpr ⟨endDifferent,mem⟩)
    · rintro (core | ⟨i,_,eq⟩)
      · rw [D.frozen] at core
        exact (Finset.mem_erase.mp core).2
      · exact (listed ⟨i,eq⟩).elim

theorem roundingFace_exceptionalCone {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (exceptional : ExceptionalMask hm F) :
    ∃ A : Allocation 3 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧
      ∀ B, RoundsFace hm F B → SmallAgentFlag.OneClose A B := by
  let cover := (roundingFace_cutBounds hm F).1
  obtain ⟨P⟩ := pattern_of_mask cover exceptional
  obtain ⟨D⟩ := prepare_cone P exceptional.1 exceptional.2.1
  exact cone_from_square_bundles D.position D.data D.geometry
    (squares_from_preparation D exceptional.2.1)


end FairDivision.BF.Addendum.SmallThreeExceptionalGeometry
