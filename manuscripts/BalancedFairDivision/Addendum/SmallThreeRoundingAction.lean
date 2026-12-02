import BalancedFairDivision.Addendum.SmallAgentHallRows
import BalancedFairDivision.Addendum.SmallThreeRoundingWeights

/-! Relabeling the masks and carriers of the three-agent grid. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingAction

open FairDivision.Topology
open SmallAgentFlag SmallAgentHallMap SmallThreeGridModel SmallThreeRoundingWeights

def ConeCandidate {m : ℕ} (hm : 0 < m) (F : GridFace m) (A : Allocation 3 m) : Prop :=
  Good A ∧ ∀ B, RoundsFace hm F B → OneClose A B

def roundingCarrier {m : ℕ} (hm : 0 < m) (F : GridFace m) : Set (FlagPoint 3 m) :=
  {x | let support := finiteSimplexSupport x.val
       (∀ A ∈ support, RoundsFace hm F A) ∨
       (ExceptionalMask hm F ∧ ∃ A ∈ support, ConeCandidate hm F A ∧
         ∀ B ∈ support, B = A ∨ RoundsFace hm F B)}

noncomputable def relabelGridFace {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3))
    (F : GridFace m) : GridFace m :=
  ⟨F.val.map (gridRelabel p).toEmbedding, (gridFace_action hm p F).1⟩

theorem roundsFace_relabel_iff {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3))
    (F : GridFace m) (A : Allocation 3 m) :
    RoundsFace hm (relabelGridFace hm p F) (relabelAllocation p A) ↔ RoundsFace hm F A := by
  have balanced : IsBalanced (relabelAllocation p A) ↔ IsBalanced A := by
    constructor
    · intro before s
      simpa only [bundle_relabel, Equiv.symm_apply_apply] using before (p s)
    · intro before s
      simpa only [bundle_relabel] using before (p.symm s)
  have compatible (g : Fin m) : (relabelAllocation p A) g ∈ allowedAt hm (relabelGridFace hm p F) g ↔
      A g ∈ allowedAt hm F g := by
    rw [show allowedAt hm (relabelGridFace hm p F) g = _ from mask_relabel hm p F g]
    constructor
    · intro member
      obtain ⟨s, hs, equal⟩ := Finset.mem_map.mp member
      have actual : s = A g := p.injective equal
      rwa [actual] at hs
    · intro member
      exact Finset.mem_map.mpr ⟨A g, member, rfl⟩
  exact ⟨fun h => ⟨balanced.mp h.1, fun g => (compatible g).mp (h.2 g)⟩,
    fun h => ⟨balanced.mpr h.1, fun g => (compatible g).mpr (h.2 g)⟩⟩

theorem exceptionalMask_relabel_iff {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3))
    (F : GridFace m) : ExceptionalMask hm (relabelGridFace hm p F) ↔ ExceptionalMask hm F := by
  have mapMask (g : Fin m) : allowedAt hm (relabelGridFace hm p F) g = (allowedAt hm F g).map p.toEmbedding :=
    mask_relabel hm p F g
  have partial_eq : partialItems hm (relabelGridFace hm p F) = partialItems hm F := by
    ext g
    simp only [partialItems, Finset.mem_filter, Finset.mem_univ, true_and, mapMask, Finset.card_map]
  unfold ExceptionalMask
  rw [partial_eq]
  constructor
  · rintro ⟨four, divisible, center, has⟩
    refine ⟨four, divisible, p.symm center, ?_⟩
    intro g hg
    have member := has g hg
    rw [mapMask] at member
    obtain ⟨s, hs, equal⟩ := Finset.mem_map.mp member
    have actual : s = p.symm center := p.eq_symm_apply.mpr equal
    rwa [actual] at hs
  · rintro ⟨four, divisible, center, has⟩
    refine ⟨four, divisible, p center, ?_⟩
    intro g hg
    rw [mapMask]
    exact Finset.mem_map.mpr ⟨center, has g hg, rfl⟩

theorem coneCandidate_relabel_iff {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3))
    (F : GridFace m) (A : Allocation 3 m) :
    ConeCandidate hm (relabelGridFace hm p F) (relabelAllocation p A) ↔ ConeCandidate hm F A := by
  constructor
  · rintro ⟨good, close⟩
    refine ⟨(good_relabel_iff p A).mp good, ?_⟩
    intro B base
    apply (oneClose_relabel_iff p A B).mp
    exact close (relabelAllocation p B) ((roundsFace_relabel_iff hm p F B).mpr base)
  · rintro ⟨good, close⟩
    refine ⟨(good_relabel_iff p A).mpr good, ?_⟩
    intro B base
    obtain ⟨C, rfl⟩ := (relabelAllocation p).surjective B
    exact (oneClose_relabel_iff p A C).mpr (close C ((roundsFace_relabel_iff hm p F C).mp base))

theorem roundingCarrier_mono_of_stable {m : ℕ} (hm : 0 < m) {F G : GridFace m}
    (subset : F.val ⊆ G.val) (stable : ExceptionalMask hm F → allowedAt hm F = allowedAt hm G) :
    roundingCarrier hm F ⊆ roundingCarrier hm G := by
  intro x member
  rcases member with base | apex
  · exact Or.inl fun A hA => ⟨(base A hA).1,
      fun g => allowedAt_mono hm subset g ((base A hA).2 g)⟩
  · have equal : roundingCarrier hm F = roundingCarrier hm G := by
      unfold roundingCarrier ConeCandidate ExceptionalMask partialItems RoundsFace
      rw [stable apex.1]
    rw [← equal]
    exact Or.inr apex


end FairDivision.BF.Addendum.SmallThreeRoundingAction
