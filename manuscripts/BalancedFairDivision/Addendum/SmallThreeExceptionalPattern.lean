import BalancedFairDivision.Addendum.SmallThreeFiveCutFace
import BalancedFairDivision.Addendum.SmallThreeExceptionalWord

/-! The exceptional incidence pattern fixes the five run labels and the
whole sizes of its two leaves. -/

set_option autoImplicit false
open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeExceptionalPattern

open SmallThreeGridModel SmallThreeRoundingWeights SmallThreeCutIncidence
open SmallThreeRoundingEncoding SmallThreeFiveCutFace SmallThreeExceptionalWord

structure ExceptionalPattern {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (cover : ∀ g, (allowedAt hm F g).Nonempty) where
  runs : FiveCutFace hm F
  center : Fin 3
  outer : Fin 3
  middle : Fin 3
  outer_ne_center : outer ≠ center
  middle_ne_center : middle ≠ center
  outer_ne_middle : outer ≠ middle
  word0 : runs.label 0 = outer
  word1 : runs.label 1 = center
  word2 : runs.label 2 = middle
  word3 : runs.label 3 = center
  word4 : runs.label 4 = outer
  outer_size : (frozenCore cover outer).card = m / 3 - 1
  middle_size : (frozenCore cover middle).card = m / 3 - 1

private theorem total_capacity {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    (∑ s : Fin 3, (partialAllowed hm F s).card) =
      ∑ g ∈ partialItems hm F, (allowedAt hm F g).card := by
  classical
  calc
    _ = ∑ s : Fin 3, ∑ g ∈ partialItems hm F, if s ∈ allowedAt hm F g then 1 else 0 := by
      simp only [partialAllowed, Finset.card_filter]
    _ = ∑ g ∈ partialItems hm F, ∑ s : Fin 3, if s ∈ allowedAt hm F g then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun g _ => ?_)
      have filtered : Finset.univ.filter (fun s : Fin 3 => s ∈ allowedAt hm F g) =
          allowedAt hm F g := by ext s; simp
      rw [← Finset.card_filter, filtered]

theorem pattern_of_mask {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (cover : ∀ g, (allowedAt hm F g).Nonempty) (exceptional : ExceptionalMask hm F) :
    Nonempty (ExceptionalPattern cover) := by
  classical
  obtain ⟨four, divisible, center, allCenter⟩ := exceptional
  obtain ⟨runs⟩ := exists_fiveCutFace hm F four
  have appears (s : Fin 3) : (partialAllowed hm F s).Nonempty := by
    obtain ⟨g,hg,allowed⟩ := roundingFace_allRows_partial hm F four s
    exact ⟨g,Finset.mem_filter.mpr ⟨hg,allowed⟩⟩
  have lower (s : Fin 3) : 2 ≤ (partialAllowed hm F s).card :=
    two_le_partial_capacity_of_integer hm F cover divisible s (appears s)
  have total : (∑ s : Fin 3, (partialAllowed hm F s).card) ≤ 8 := by
    rw [total_capacity]
    have bound := (roundingFace_cutBounds hm F).2.2
    omega
  have centerCount : (partialAllowed hm F center).card = 4 := by
    unfold partialAllowed
    rw [Finset.filter_eq_self.mpr allCenter]
    exact four
  let leaves := (Finset.univ : Finset (Fin 3)).erase center
  have leavesCard : leaves.card = 2 := by simp [leaves, Finset.card_erase_of_mem (Finset.mem_univ center)]
  obtain ⟨a,b,neAB,setLeaves⟩ := Finset.card_eq_two.mp leavesCard
  have twoLeaves : (partialAllowed hm F a).card + (partialAllowed hm F b).card ≤ 4 := by
    have totalSplit := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 3)))
      (fun s => (partialAllowed hm F s).card) (Finset.mem_univ center)
    change (∑ s ∈ leaves, (partialAllowed hm F s).card) +
      (partialAllowed hm F center).card = ∑ s : Fin 3, (partialAllowed hm F s).card at totalSplit
    rw [setLeaves, Finset.sum_pair neAB, centerCount] at totalSplit
    omega
  have countLeaf (s : Fin 3) (different : s ≠ center) :
      (partialAllowed hm F s).card = 2 := by
    have member : s ∈ leaves := Finset.mem_erase.mpr ⟨different,Finset.mem_univ _⟩
    rw [setLeaves, Finset.mem_insert, Finset.mem_singleton] at member
    have la := lower a
    have lb := lower b
    rcases member with rfl | rfl <;> omega
  have adjacent (i : Fin 4) : runs.label i.castSucc ≠ runs.label i.succ ∧
      (runs.label i.castSucc = center ∨ runs.label i.succ = center) := by
    have partialMem := (runs.cut_iff (runs.item i)).mpr ⟨i,rfl⟩
    have count := (Finset.mem_filter.mp partialMem).2
    have central := allCenter (runs.item i) partialMem
    rw [runs.adjacent i] at count central
    refine ⟨fun same => ?_,?_⟩
    · simp [same] at count
    · simpa only [Finset.mem_insert, Finset.mem_singleton, eq_comm] using central
  have leafEdges (s : Fin 3) (different : s ≠ center) :
      (Finset.univ.filter fun i : Fin 4 => runs.label i.castSucc = s ∨ runs.label i.succ = s).card
        = 2 := by
    let e : Fin 4 ↪ Fin m := ⟨runs.item,runs.increasing.injective⟩
    let edges := Finset.univ.filter fun i : Fin 4 => runs.label i.castSucc = s ∨ runs.label i.succ = s
    have image : edges.map e = partialAllowed hm F s := by
      ext g
      unfold partialAllowed
      rw [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨i,atEdge,rfl⟩
        change runs.item i ∈ partialItems hm F ∧ s ∈ allowedAt hm F (runs.item i)
        refine ⟨(runs.cut_iff _).mpr ⟨i,rfl⟩,?_⟩
        rw [runs.adjacent]
        simpa only [Finset.mem_insert, Finset.mem_singleton, eq_comm] using
          (Finset.mem_filter.mp atEdge).2
      · rintro ⟨inPartial,allowed⟩
        obtain ⟨i,rfl⟩ := (runs.cut_iff g).mp inPartial
        rw [runs.adjacent] at allowed
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          simpa only [Finset.mem_insert, Finset.mem_singleton, eq_comm] using allowed⟩,rfl⟩
    have count := countLeaf s different
    rw [← image, Finset.card_map] at count
    exact count
  obtain ⟨outer,middle,oNe,mNe,leafNe,w0,w1,w2,w3,w4⟩ :=
    exceptional_word runs.label center runs.occurrences adjacent leafEdges
  have core_size (s : Fin 3) (different : s ≠ center) :
      (frozenCore cover s).card = m / 3 - 1 := by
    obtain ⟨positive,bound⟩ := integer_residual_bounds hm F cover divisible s (appears s)
    have capacity := countLeaf s different
    have coreLe := frozenCore_card_le hm F cover s
    omega
  exact ⟨⟨runs,center,outer,middle,oNe,mNe,leafNe,w0,w1,w2,w3,w4,
    core_size outer oNe,core_size middle mNe⟩⟩


end FairDivision.BF.Addendum.SmallThreeExceptionalPattern
