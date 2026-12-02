import BalancedFairDivision.Addendum.SmallThreeExceptionalPattern
import BalancedFairDivision.Addendum.SmallThreeExceptionalOwners

/-! The five ordered runs supply the cores and endpoint of the finite cone. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.BF.Addendum.SmallThreePreparedCone

open SmallThreeGridModel SmallThreeRoundingWeights SmallThreeRoundingEncoding
open SmallThreeFiveCutFace FairDivision.Cake.OrderedCutIncidence.FiveInteriors SmallThreeExceptionalPattern
open ThreeAgentExceptionalCone SmallThreeExceptionalOwners

structure PreparedCone {m : ℕ} {hm : 0 < m} {F : GridFace m}
    {cover : ∀ g, (allowedAt hm F g).Nonempty} (P : ExceptionalPattern cover) where
  position : Equiv.Perm (Fin 3)
  center_position : position 0 = P.center
  outer_position : position 1 = P.outer
  middle_position : position 2 = P.middle
  data : CorePartition m
  geometry : IntervalAssumptions data
  cut_item : ∀ i : Fin 4, data.item i.castSucc = P.runs.item (cutOrder i)
  endpoint_core : data.item (Fin.last 4) ∈ frozenCore cover P.outer
  frozen : ∀ s, data.core s = (frozenCore cover (position s)).erase (data.item (Fin.last 4))

private theorem frozen_as_union {m : ℕ} {hm : 0 < m} {F : GridFace m}
    {cover : ∀ g, (allowedAt hm F g).Nonempty} (P : ExceptionalPattern cover) (s : Fin 3) :
    frozenCore cover s =
      (Finset.univ.filter fun i => P.runs.label i = s).biUnion (fiveInterior P.runs.item) := by
  classical
  ext g
  rw [frozenCore_five_interiors P.runs cover]
  simp [and_comm]

private theorem label_word {m : ℕ} {hm : 0 < m} {F : GridFace m}
    {cover : ∀ g, (allowedAt hm F g).Nonempty} (P : ExceptionalPattern cover) :
    P.runs.label = ![P.outer,P.center,P.middle,P.center,P.outer] := by
  funext i
  fin_cases i
  · exact P.word0
  · exact P.word1
  · exact P.word2
  · exact P.word3
  · exact P.word4

private theorem core_shapes {m : ℕ} {hm : 0 < m} {F : GridFace m}
    {cover : ∀ g, (allowedAt hm F g).Nonempty} (P : ExceptionalPattern cover) :
    frozenCore cover P.center =
        itemInterval m ((P.runs.item 0).val+1) (P.runs.item 1).val ∪
          itemInterval m ((P.runs.item 2).val+1) (P.runs.item 3).val ∧
      frozenCore cover P.outer = itemInterval m 0 (P.runs.item 0).val ∪
          itemInterval m ((P.runs.item 3).val+1) m ∧
      frozenCore cover P.middle =
        itemInterval m ((P.runs.item 1).val+1) (P.runs.item 2).val := by
  classical
  have centerIndices : (Finset.univ.filter fun i => P.runs.label i = P.center) = {1,3} := by
    rw [label_word P]
    ext i
    fin_cases i <;> simp [P.outer_ne_center, P.middle_ne_center]
  have outerIndices : (Finset.univ.filter fun i => P.runs.label i = P.outer) = {0,4} := by
    rw [label_word P]
    ext i
    fin_cases i <;> simp [P.outer_ne_center.symm, P.outer_ne_middle.symm]
  have middleIndices : (Finset.univ.filter fun i => P.runs.label i = P.middle) = {2} := by
    rw [label_word P]
    ext i
    fin_cases i <;> simp [P.middle_ne_center.symm,P.outer_ne_middle]
  refine ⟨?_,?_ ,?_⟩
  · rw [frozen_as_union P, centerIndices, Finset.biUnion_insert, Finset.singleton_biUnion]
    rfl
  · rw [frozen_as_union P, outerIndices, Finset.biUnion_insert, Finset.singleton_biUnion]
    rfl
  · rw [frozen_as_union P, middleIndices, Finset.singleton_biUnion]
    rfl

set_option maxHeartbeats 1200000 in
-- The field equalities expand the finite word and the five-item embedding.
theorem prepare_cone {m : ℕ} {hm : 0 < m} {F : GridFace m}
    {cover : ∀ g, (allowedAt hm F g).Nonempty} (P : ExceptionalPattern cover)
    (four : (partialItems hm F).card = 4) (divisible : m % 3 = 0) :
    Nonempty (PreparedCone P) := by
  classical
  obtain ⟨shapeA,shapeB,shapeC⟩ := core_shapes P
  have enoughItems : 4 ≤ m := by
    have h := Finset.card_le_univ (partialItems hm F)
    simpa only [four,Fintype.card_fin] using h
  have outerNonempty : (frozenCore cover P.outer).Nonempty :=
    Finset.card_pos.mp (by rw [P.outer_size]; omega)
  have existsEndpoint : ∃ e ∈ frozenCore cover P.outer,
      (e.val = 0 ∧ 0 < (P.runs.item 0).val) ∨
        (e.val+1 = m ∧ (P.runs.item 3).val+1 < m) := by
    obtain ⟨g,hg⟩ := outerNonempty
    rw [shapeB] at hg
    rcases Finset.mem_union.mp hg with head | tail
    · have before : g.val < (P.runs.item 0).val := (Finset.mem_filter.mp head).2.2
      have firstCut : 0 < (P.runs.item 0).val := (Nat.zero_le _).trans_lt before
      let e : Fin m := ⟨0,hm⟩
      refine ⟨e,?_ ,Or.inl ⟨rfl,firstCut⟩⟩
      rw [shapeB]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.zero_le _, firstCut⟩))
    · have lower : (P.runs.item 3).val+1 ≤ g.val := (Finset.mem_filter.mp tail).2.1
      have lastCut : (P.runs.item 3).val+1 < m := lower.trans_lt g.isLt
      let e : Fin m := ⟨m-1,by omega⟩
      refine ⟨e,?_,Or.inr ⟨by dsimp [e]; omega,lastCut⟩⟩
      rw [shapeB]
      apply Finset.mem_union.mpr
      right
      simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and, e]
      omega
  obtain ⟨e,eCore,eEndpoint⟩ := existsEndpoint
  have eWhole := ((mem_frozenCore_iff _ _ _).mp eCore).1
  have eOutside (i : Fin 4) : P.runs.item i ≠ e := fun h =>
    eWhole ((P.runs.cut_iff e).mpr ⟨i,h⟩)
  let role : Fin 3 → Fin 3 := ![P.center,P.outer,P.middle]
  have roleInjective : Function.Injective role := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [role,P.outer_ne_center,P.middle_ne_center,
      P.outer_ne_middle,P.outer_ne_center.symm,P.middle_ne_center.symm,P.outer_ne_middle.symm]
  let p : Equiv.Perm (Fin 3) := Equiv.ofBijective role roleInjective.bijective_of_finite
  have p0 : p 0 = P.center := rfl
  have p1 : p 1 = P.outer := rfl
  have p2 : p 2 = P.middle := rfl
  let picks (i : Fin 4) := P.runs.item (cutOrder i)
  let eMap : Fin 5 ↪ Fin m := ⟨Fin.snoc picks e,
    Fin.snoc_injective_of_injective (P.runs.increasing.injective.comp cutOrder.injective)
      (fun ⟨i,eq⟩ => eOutside (cutOrder i) eq)⟩
  have atCut (i : Fin 4) : eMap i.castSucc = P.runs.item (cutOrder i) := by
    change Fin.snoc (α := fun _ => Fin m) picks e i.castSucc = picks i
    simp only [Fin.snoc_castSucc]
  have atEnd : eMap (Fin.last 4) = e := by
    change Fin.snoc (α := fun _ => Fin m) picks e (Fin.last 4) = e
    simp only [Fin.snoc_last]
  let core (s : Fin 3) := (frozenCore cover (p s)).erase e
  have separated (s : Fin 3) (index : Fin 5) : eMap index ∉ core s := by
    induction index using Fin.lastCases with
    | last => rw [atEnd]; exact Finset.notMem_erase _ _
    | cast i =>
      rw [atCut]
      intro member
      have frozen := (Finset.mem_erase.mp member).2
      exact ((mem_frozenCore_iff _ _ _).mp frozen).1
        ((P.runs.cut_iff _).mpr ⟨cutOrder i,rfl⟩)
  have unique (g : Fin m) (absent : ∀ i, eMap i ≠ g) : ∃! s, g ∈ core s := by
    have notPartial : g ∉ partialItems hm F := by
      intro part
      obtain ⟨i,eq⟩ := (P.runs.cut_iff g).mp part
      exact absent (cutOrder.symm i).castSucc (by rw [atCut,cutOrder.apply_symm_apply,eq])
    have outsideEnd : g ≠ e := by intro same; exact absent (Fin.last 4) (atEnd.trans same.symm)
    let s := p.symm (wholeOwner cover g)
    refine ⟨s,Finset.mem_erase.mpr ⟨outsideEnd,?_⟩,?_⟩
    · refine (mem_frozenCore_iff _ _ _).mpr ⟨notPartial,?_⟩
      simpa only [s,Equiv.apply_symm_apply] using wholeOwner_allowed cover g
    · intro t ht
      have allowed := ((mem_frozenCore_iff _ _ _).mp (Finset.mem_erase.mp ht).2).2
      exact p.injective ((wholeOwner_unique cover notPartial allowed).trans
        (p.apply_symm_apply (wholeOwner cover g)).symm)
  let data : CorePartition m := ⟨eMap,core,separated,unique⟩
  have d0 : data.item 0 = P.runs.item 0 := atCut 0
  have d1 : data.item 1 = P.runs.item 3 := atCut 1
  have d2 : data.item 2 = P.runs.item 1 := atCut 2
  have d3 : data.item 3 = P.runs.item 2 := atCut 3
  have notInOther {s : Fin 3} (nd : s ≠ P.outer) : e ∉ frozenCore cover s := by
    intro h
    have sAllowed := ((mem_frozenCore_iff _ _ _).mp h).2
    have oAllowed := ((mem_frozenCore_iff _ _ _).mp eCore).2
    exact nd ((wholeOwner_unique cover eWhole sAllowed).trans
      (wholeOwner_unique cover eWhole oAllowed).symm)
  have geometry : IntervalAssumptions data := by
    constructor
    · rw [d0,d1,d2,d3]
      exact ⟨P.runs.increasing (by decide),P.runs.increasing (by decide),
        P.runs.increasing (by decide)⟩
    · rw [d0,d1]
      change ((eMap (Fin.last 4)).val = 0 ∧ 0 < (P.runs.item 0).val) ∨
        ((eMap (Fin.last 4)).val+1 = m ∧ (P.runs.item 3).val+1 < m)
      rwa [atEnd]
    · change core 0 = _
      rw [d0,d1,d2,d3]
      unfold core
      rw [p0,Finset.erase_eq_of_notMem (notInOther P.outer_ne_center.symm),shapeA]
    · change core 1 = _
      rw [d0,d1]
      unfold core
      rw [p1,shapeB]
      rfl
    · change core 2 = _
      rw [d2,d3]
      unfold core
      rw [p2,Finset.erase_eq_of_notMem (notInOther P.outer_ne_middle.symm),shapeC]
  refine ⟨⟨p,p0,p1,p2,data,geometry,atCut,?_,?_⟩⟩
  · change eMap (Fin.last 4) ∈ frozenCore cover P.outer
    rwa [atEnd]
  · intro s
    change core s = (frozenCore cover (p s)).erase (eMap (Fin.last 4))
    rw [atEnd]


end FairDivision.BF.Addendum.SmallThreePreparedCone
