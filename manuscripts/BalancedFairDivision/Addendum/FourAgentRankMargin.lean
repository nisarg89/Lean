import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max

/-! A common positive threshold excludes finitely many incompatible pairs
whose continuous defects never vanish together on a compact domain. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentRankMargin

theorem exists_rank_margin {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {V W : Type*} [Fintype V] [Fintype W] (d : V → C(X, ℝ)) (e : W → C(X, ℝ))
    (legal : V → W → Prop) (hnonneg : ∀ v w x, 0 ≤ d v x ∧ 0 ≤ e w x)
    (hzero : ∀ v w x, d v x = 0 → e w x = 0 → legal v w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v w x, d v x < ε → e w x < ε → legal v w := by
  classical
  have margin (pair : V × W) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x, d pair.1 x < δ → e pair.2 x < δ → legal pair.1 pair.2 := by
    by_cases allowed : legal pair.1 pair.2
    · exact ⟨1, zero_lt_one, fun _ _ _ => allowed⟩
    let g : X → ℝ := fun x => max (d pair.1 x) (e pair.2 x)
    have continuous_g : Continuous g := (d pair.1).continuous.max (e pair.2).continuous
    have positive_g (x : X) (_ : x ∈ Set.univ) : 0 < g x := by
      obtain ⟨hd, he⟩ := hnonneg pair.1 pair.2 x
      by_contra! nonpositive
      apply allowed (hzero pair.1 pair.2 x ?_ ?_)
      · exact le_antisymm ((le_max_left _ _).trans nonpositive) hd
      · exact le_antisymm ((le_max_right _ _).trans nonpositive) he
    obtain ⟨δ, hδ, bound⟩ := isCompact_univ.exists_forall_le' continuous_g.continuousOn positive_g
    refine ⟨δ, hδ, fun x hx hy => False.elim ?_⟩
    exact (not_lt_of_ge (bound x (Set.mem_univ x))) (max_lt hx hy)
  choose delta positive capacity using margin
  let all : Finset ℝ := insert 1 (Finset.univ.image delta)
  have nonempty : all.Nonempty := Finset.insert_nonempty _ _
  let ε := all.min' nonempty
  have positiveε : 0 < ε := by
    have member : ε ∈ all := Finset.min'_mem _ nonempty
    rw [Finset.mem_insert] at member
    rcases member with equal | inImage
    · rw [equal]
      exact zero_lt_one
    · obtain ⟨pair, _, equal⟩ := Finset.mem_image.mp inImage
      exact equal ▸ positive pair
  refine ⟨ε, positiveε, ?_⟩
  intro v w x hd he
  have bound : ε ≤ delta (v, w) := Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem delta (Finset.mem_univ (v, w))))
  exact capacity (v, w) x (hd.trans_le bound) (he.trans_le bound)


end FairDivision.BF.Addendum.FourAgentRankMargin
