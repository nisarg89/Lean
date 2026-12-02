import BalancedFairDivision.Addendum.SmallThreeExceptionalPattern
import BalancedFairDivision.Addendum.SmallThreeExceptionalOwners

/-! The two leaf cardinalities force every rounded allocation onto the
finite square. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeSquareRounding

open FairDivision SmallThreeGridModel SmallThreeRoundingWeights SmallThreeRoundingEncoding
open SmallThreeExceptionalPattern SmallThreeExceptionalOwners ThreeAgentExceptionalCone

theorem owner_whole_iff {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (cover : ∀ g, (allowedAt hm F g).Nonempty)
    {B : Allocation 3 m} (rounds : RoundsFace hm F B) {g : Fin m}
    (whole : g ∉ partialItems hm F) (s : Fin 3) :
    B g = s ↔ g ∈ frozenCore cover s := by
  rw [mem_frozenCore_iff]
  refine ⟨fun h => ⟨whole, h ▸ rounds.2 g⟩, fun h => ?_⟩
  exact (wholeOwner_unique cover whole (rounds.2 g)).trans
    (wholeOwner_unique cover whole h.2).symm

private theorem rounded_bundle_decomposition {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (cover : ∀ g, (allowedAt hm F g).Nonempty)
    {B : Allocation 3 m} (rounds : RoundsFace hm F B) (s : Fin 3) :
    bundle B s = frozenCore cover s ∪ (partialItems hm F).filter (fun g => B g = s) := by
  classical
  ext g
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases part : g ∈ partialItems hm F
  · simp [part, mem_frozenCore_iff]
  · rw [← owner_whole_iff cover rounds part]
    simp [part]

private theorem assigned_partial_count {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (cover : ∀ g, (allowedAt hm F g).Nonempty)
    {B : Allocation 3 m} (rounds : RoundsFace hm F B) (divisible : m % 3 = 0)
    (s : Fin 3) (core_size : (frozenCore cover s).card = m/3-1) :
    ((partialItems hm F).filter (fun g => B g = s)).card = 1 := by
  classical
  have disjoint : Disjoint (frozenCore cover s) ((partialItems hm F).filter (fun g => B g = s)) :=
    Finset.disjoint_left.mpr fun _ hcore hpart =>
      ((mem_frozenCore_iff _ _ _).mp hcore).1 (Finset.mem_filter.mp hpart).1
  have size := rounds.1 s
  rw [rounded_bundle_decomposition cover rounds, Finset.card_union_of_disjoint disjoint, core_size] at size
  simp only [upperSize, divisible, ite_true] at size
  omega

theorem rounding_cut_owners {m : ℕ} {hm : 0 < m} {F : GridFace m}
    {cover : ∀ g, (allowedAt hm F g).Nonempty} (P : ExceptionalPattern cover)
    (p : Equiv.Perm (Fin 3)) (p0 : p 0 = P.center) (p1 : p 1 = P.outer) (p2 : p 2 = P.middle)
    (divisible : m % 3 = 0) {B : Allocation 3 m} (rounds : RoundsFace hm F B) :
    ∃ outer inner : Fin 2, ∀ i : Fin 4,
      B (P.runs.item (cutOrder i)) = p (squareOwner outer inner i.castSucc) := by
  classical
  let owners (i : Fin 4) := p.symm (B (P.runs.item i))
  let word : Fin 5 → Fin 3 := ![1,0,2,0,1]
  have labels (i : Fin 5) : P.runs.label i = p (word i) := by
    fin_cases i
    · exact P.word0.trans p1.symm
    · exact P.word1.trans p0.symm
    · exact P.word2.trans p2.symm
    · exact P.word3.trans p0.symm
    · exact P.word4.trans p1.symm
  have masks : ∀ i : Fin 4, normalizedAllowed i = {word i.castSucc,word i.succ} := by
    dsimp only [word]
    decide +kernel
  have ownership (i : Fin 4) : owners i ∈ normalizedAllowed i := by
    have belongs := rounds.2 (P.runs.item i)
    rw [P.runs.adjacent] at belongs
    rw [masks]
    simp only [Finset.mem_insert, Finset.mem_singleton, labels] at belongs ⊢
    exact belongs.imp (fun e => p.symm_apply_eq.mpr e) (fun e => p.symm_apply_eq.mpr e)
  let e : Fin 4 ↪ Fin m := ⟨P.runs.item,P.runs.increasing.injective⟩
  have matched (s : Fin 3) :
      (Finset.univ.filter (fun i => owners i = s)).map e =
        (partialItems hm F).filter (fun g => B g = p s) := by
    ext g
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have equation := (Finset.mem_filter.mp hi).2
      exact ⟨(P.runs.cut_iff _).mpr ⟨i,rfl⟩,p.symm_apply_eq.mp equation⟩
    · rintro ⟨member,value⟩
      obtain ⟨i,rfl⟩ := (P.runs.cut_iff g).mp member
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.symm_apply_eq.mpr value⟩,rfl⟩
  have counts (s : Fin 3) (size : (frozenCore cover (p s)).card = m/3-1) :
      (Finset.univ.filter fun i => owners i = s).card = 1 := by
    have part := assigned_partial_count cover rounds divisible (p s) size
    rw [← matched s, Finset.card_map] at part
    exact part
  obtain ⟨outer,inner,forms⟩ := normalized_square_words owners ownership
    (counts 1 (by rw [p1]; exact P.outer_size)) (counts 2 (by rw [p2]; exact P.middle_size))
  exact ⟨outer,inner,fun i => p.symm_apply_eq.mp (forms i)⟩


end FairDivision.BF.Addendum.SmallThreeSquareRounding
