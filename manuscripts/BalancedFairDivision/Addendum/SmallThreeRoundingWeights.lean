import BalancedFairDivision.Addendum.HeterogeneousTwoEquivariantFavorite
import BalancedFairDivision.Addendum.SmallThreeGridModel
import Mathlib.Tactic.FieldSimp

/-! Normalized lattice vertices and means of grid faces in the cake slice. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingWeights

open FairDivision.Topology
open FairDivision.Topology.ConstrainedNecklace.Configuration
open HeterogeneousTwoEquivariantFavorite FairDivision.Cake.NecklaceItemOverlaps SmallThreeGridModel
open scoped BigOperators Classical

private theorem gridRow_cast {m : ℕ} (k : GridVertex m) (s : Fin 3) :
    (∑ c : Slot 3, ((k.val (s, c)).val : ℝ)) = m := by
  exact_mod_cast k.property.1 s

noncomputable def gridPoint {m : ℕ} (hm : 0 < m) (k : GridVertex m) : Weights 3 := by
  have mPositive : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ((k.val a).val : ℝ) / (3 * (m : ℝ)), fun a => by positivity, ?_⟩
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  simp only [gridRow_cast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  exact div_self (by positivity)

theorem gridPoint_labelMass {m : ℕ} (hm : 0 < m) (k : GridVertex m) (s : Fin 3) :
    labelMass (gridPoint hm k) s = (3 : ℝ)⁻¹ := by
  have mNonzero : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change (∑ c : Slot 3, ((k.val (s, c)).val : ℝ) / (3 * (m : ℝ))) = (3 : ℝ)⁻¹
  rw [← Finset.sum_div, gridRow_cast]
  field_simp [mNonzero]

noncomputable def facePoint {m : ℕ} (hm : 0 < m) (F : GridFace m) : Weights 3 := by
  have cardinalPos : 0 < F.val.card := Finset.card_pos.mpr F.property.1
  refine ⟨fun a => (∑ k ∈ F.val, (gridPoint hm k).val a) / F.val.card, ?_, ?_⟩
  · intro a
    exact div_nonneg (Finset.sum_nonneg fun k _ => (gridPoint hm k).property.1 a) (by positivity)
  · rw [← Finset.sum_div, Finset.sum_comm]
    simp only [(gridPoint hm _).property.2, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast cardinalPos.ne')

theorem facePoint_mem_slice {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    facePoint hm F ∈ slice 3 := by
  have cardinalPos : 0 < F.val.card := Finset.card_pos.mpr F.property.1
  refine ⟨?_, ?_⟩
  · change Allowed (finiteSimplexSupport (facePoint hm F))
    refine F.property.2.2.1.mono ?_
    intro a ha
    by_contra outside
    have vanish (k : GridVertex m) (hk : k ∈ F.val) : (gridPoint hm k).val a = 0 := by
      have absent : a ∉ gridSupport k.val := fun h =>
        outside (Finset.mem_biUnion.mpr ⟨k, hk, h⟩)
      have value : (k.val a).val = 0 := by simpa [gridSupport] using absent
      change ((k.val a).val : ℝ) / (3 * (m : ℝ)) = 0
      simp [value]
    have positive := (mem_finiteSimplexSupport_iff (facePoint hm F) a).mp ha
    change 0 < (∑ k ∈ F.val, (gridPoint hm k).val a) / F.val.card at positive
    rw [Finset.sum_eq_zero vanish, zero_div] at positive
    exact (lt_irrefl _ positive)
  · intro s
    change (∑ c : Slot 3, (∑ k ∈ F.val, (gridPoint hm k).val (s, c)) / F.val.card) = (3 : ℝ)⁻¹
    rw [← Finset.sum_div, Finset.sum_comm]
    change (∑ k ∈ F.val, labelMass (gridPoint hm k) s) / F.val.card = _
    simp only [gridPoint_labelMass, Finset.sum_const, nsmul_eq_mul]
    field_simp [show ((F.val.card : ℕ) : ℝ) ≠ 0 by exact_mod_cast cardinalPos.ne']

noncomputable def allowedAt {m : ℕ} (hm : 0 < m) (F : GridFace m) (g : Fin m) :
    Finset (Fin 3) := Finset.univ.filter fun s =>
  ∃ k ∈ F.val, 0 < overlap (gridPoint hm k) s g

noncomputable def partialItems {m : ℕ} (hm : 0 < m) (F : GridFace m) : Finset (Fin m) :=
  Finset.univ.filter fun g => 2 ≤ (allowedAt hm F g).card

def ExceptionalMask {m : ℕ} (hm : 0 < m) (F : GridFace m) : Prop :=
  (partialItems hm F).card = 4 ∧ m % 3 = 0 ∧
    ∃ center : Fin 3, ∀ g ∈ partialItems hm F, center ∈ allowedAt hm F g

def RoundsFace {m : ℕ} (hm : 0 < m) (F : GridFace m) (A : Allocation 3 m) : Prop :=
  IsBalanced A ∧ ∀ g, A g ∈ allowedAt hm F g

theorem allowedAt_mono {m : ℕ} (hm : 0 < m) {F G : GridFace m}
    (subset : F.val ⊆ G.val) (g : Fin m) : allowedAt hm F g ⊆ allowedAt hm G g := by
  intro s member
  obtain ⟨k, hk, positive⟩ := (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, subset hk, positive⟩

private theorem gridPoint_relabel {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3)) (k : GridVertex m) :
    gridPoint hm (gridRelabel p k) = relabel p (gridPoint hm k) := by
  apply Subtype.ext
  funext a
  obtain ⟨⟨s, c⟩, rfl⟩ := (vertexPerm p).surjective a
  change ((gridRelabel p k).val (p s, c)).val / (3 * (m : ℝ)) =
    (relabel p (gridPoint hm k)).val (p s, c)
  rw [gridRelabel_apply, relabel_apply]
  rfl

theorem mask_relabel {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3)) (F : GridFace m)
    (g : Fin m) :
    allowedAt hm ⟨F.val.map (gridRelabel p).toEmbedding, (gridFace_action hm p F).1⟩ g =
      (allowedAt hm F g).map p.toEmbedding := by
  ext position
  obtain ⟨s, rfl⟩ := p.surjective position
  simp only [allowedAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨new, ⟨k, hk, rfl⟩, positive⟩
    rw [gridPoint_relabel, overlap_relabel] at positive
    exact ⟨s, ⟨k, hk, positive⟩, rfl⟩
  · rintro ⟨_, ⟨k, hk, positive⟩, rfl⟩
    refine ⟨gridRelabel p k, ⟨k, hk, rfl⟩, ?_⟩
    rwa [gridPoint_relabel, overlap_relabel]


end FairDivision.BF.Addendum.SmallThreeRoundingWeights
