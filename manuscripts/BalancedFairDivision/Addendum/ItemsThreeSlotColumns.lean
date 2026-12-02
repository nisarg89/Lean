import BalancedFairDivision.Addendum.ItemsThreeModel
import BalancedFairDivision.Addendum.ItemsThreeSlotTarget

/-! Enumerate the active columns of an allowed face in physical slot order. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSlotColumns

open ItemsThreeModel ItemsThreeSlotTarget FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
open FairDivision.Topology.ConstrainedNecklace.Configuration
open scoped BigOperators

def activeSlots {n : ℕ} (F : AllowedFace n) : Finset (Slot n) := F.val.image Prod.snd

private def vertexSlot {n : ℕ} (F : AllowedFace n) (a : ↥F.val) : ↥(activeSlots F) :=
  ⟨a.val.2, Finset.mem_image_of_mem Prod.snd a.property⟩

private noncomputable def vertexSlotEquiv {n : ℕ} (F : AllowedFace n) :
    ↥F.val ≃ ↥(activeSlots F) := by
  refine Equiv.ofBijective (vertexSlot F) ⟨?_, ?_⟩
  · intro a b equal
    exact Subtype.ext (F.property.1.1 a.val a.property b.val b.property
      (congrArg Subtype.val equal))
  · intro c
    obtain ⟨a, ha, equal⟩ := Finset.mem_image.mp c.property
    exact ⟨⟨a, ha⟩, Subtype.ext equal⟩

noncomputable def activeVertex {n : ℕ} (F : AllowedFace n) :
    Fin (activeSlots F).card ≃ ↥F.val :=
  ((activeSlots F).orderIsoOfFin rfl).toEquiv.trans (vertexSlotEquiv F).symm

noncomputable def columnLabel {n : ℕ} (F : AllowedFace n) (c : Fin (activeSlots F).card) :
    Fin n := (activeVertex F c).val.1

private theorem activeVertex_slot {n : ℕ} (F : AllowedFace n) (c : Fin (activeSlots F).card) :
    (activeVertex F c).val.2 = ((activeSlots F).orderIsoOfFin rfl c).val :=
  congrArg Subtype.val ((vertexSlotEquiv F).apply_symm_apply ((activeSlots F).orderIsoOfFin rfl c))

theorem activeVertex_lt_iff {n : ℕ} (F : AllowedFace n)
    (c d : Fin (activeSlots F).card) :
    c < d ↔ (activeVertex F c).val.2 < (activeVertex F d).val.2 := by
  simp only [activeVertex_slot]
  exact ((activeSlots F).orderIsoOfFin rfl).lt_iff_lt.symm

theorem columnLabel_count {n : ℕ} (F : AllowedFace n) :
    ∀ s, 1 ≤ (Finset.univ.filter (fun c => columnLabel F c = s)).card ∧
      (Finset.univ.filter (fun c => columnLabel F c = s)).card ≤ 2 := by
  intro s
  have cards : (Finset.univ.filter (fun c => columnLabel F c = s)).card =
      (F.val.filter (fun a => a.1 = s)).card := by
    refine Finset.card_nbij (fun c => (activeVertex F c).val) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr ⟨(activeVertex F c).property, (Finset.mem_filter.mp hc).2⟩
    · intro c _ d _ equal
      exact (activeVertex F).injective (Subtype.ext equal)
    · intro a ha
      obtain ⟨c, equal⟩ := (activeVertex F).surjective ⟨a, (Finset.mem_filter.mp ha).1⟩
      have actual := congrArg Subtype.val equal
      refine ⟨c, ?_, actual⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (congrArg Prod.fst actual).trans (Finset.mem_filter.mp ha).2
  rw [cards]
  obtain ⟨c, hc⟩ := F.property.2 s
  have positive : (F.val.filter (fun a => a.1 = s)).Nonempty :=
    ⟨(s, c), Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  exact ⟨Finset.card_pos.mpr positive, F.property.1.2.1 s⟩

theorem slotColumn_sum {n m : ℕ} (F : AllowedFace n) (x : RoundingAmbient n m)
    (inactive : ∀ a ∉ F.val, x.1 a = ∅) (s : Fin n) :
    (∑ c, if columnLabel F c = s then (x.1 (activeVertex F c).val).card else 0) =
      ∑ c, (x.1 (s, c)).card := by
  let count (a : Vertex n) := if a.1 = s then (x.1 a).card else 0
  calc
    _ = ∑ a : ↥F.val, count a.val := (activeVertex F).sum_comp _
    _ = ∑ a ∈ F.val, count a := (Finset.sum_subtype F.val (by simp) count).symm
    _ = ∑ a : Vertex n, count a := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ absent
      simp [count, inactive a absent]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      calc
        (∑ a : Fin n, ∑ c : Slot n, count (a, c)) =
            ∑ a : Fin n, if a = s then ∑ c : Slot n, (x.1 (a, c)).card else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases same : a = s <;> simp [count, same]
        _ = _ := by simp


end FairDivision.BF.Addendum.ItemsThreeSlotColumns
