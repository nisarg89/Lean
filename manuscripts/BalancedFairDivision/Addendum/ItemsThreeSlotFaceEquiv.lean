import BalancedFairDivision.Addendum.ItemsThreeSlotColumns

/-! Convert a face carrier's ambient slots to its ordered list of active columns. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSlotFaceEquiv

open ItemsThreeModel ItemsThreeSlotTarget FairDivision.Topology.ConstrainedNecklace.FullLabelFaces ItemsThreeSlotColumns
open FairDivision.Topology.ConstrainedNecklace.Configuration
open scoped BigOperators

abbrev FaceRounding {n : ℕ} (m : ℕ) (F : AllowedFace n) :=
  OrderedRounding m (upperSize n m - 1) (n * upperSize n m - m) (columnLabel F)

private noncomputable def restrictColumns {n m : ℕ} (F : AllowedFace n)
    (x : SlotFaceTarget m F) : FaceRounding m F := by
  let raw := x.val.val
  have packing := x.property
  refine ⟨⟨fun c => raw.1 (activeVertex F c).val, raw.2⟩, ?_, ?_, ?_, packing.2.2.2.2⟩
  · intro c
    exact packing.1 (activeVertex F c).val
  · intro c d before
    exact packing.2.2.1 (activeVertex F c).val (activeVertex F d).val
      ((activeVertex_lt_iff F c d).mp before)
  · intro s
    change upperSize n m - 1 ≤
      (∑ c, if columnLabel F c = s then (raw.1 (activeVertex F c).val).card else 0)
        + (raw.2 s : ℕ)
    rw [slotColumn_sum F raw packing.2.1 s]
    exact packing.2.2.2.1 s

private noncomputable def expandRaw {n m : ℕ} (F : AllowedFace n)
    (x : FaceRounding m F) : RoundingAmbient n m :=
  ⟨fun a => if h : a ∈ F.val then x.val.1 ((activeVertex F).symm ⟨a, h⟩) else ∅, x.val.2⟩

private theorem expand_at_column {n m : ℕ} (F : AllowedFace n)
    (x : FaceRounding m F) (c : Fin (activeSlots F).card) :
    (expandRaw F x).1 (activeVertex F c).val = x.val.1 c := by
  simp only [expandRaw, dite_eq_left (activeVertex F c).property]
  change x.val.1 ((activeVertex F).symm (activeVertex F c)) = x.val.1 c
  rw [Equiv.symm_apply_apply]

private theorem expand_inactive {n m : ℕ} (F : AllowedFace n) (x : FaceRounding m F)
    (a : Vertex n) (absent : a ∉ F.val) : (expandRaw F x).1 a = ∅ := by
  simp only [expandRaw, dite_eq_right absent]

private theorem expand_valid {n m : ℕ} (F : AllowedFace n) (x : FaceRounding m F) :
    facePacking F.val (expandRaw F x) := by
  refine ⟨?_, expand_inactive F x, ?_, ?_, x.property.2.2.2⟩
  · intro a
    by_cases active : a ∈ F.val
    · simp only [expandRaw, dite_eq_left active]
      exact x.property.1 _
    · rw [expand_inactive F x a active]
      exact hasAtMostIntervals_of_card_le (by simp)
  · intro a b physical i hi j hj
    have aActive : a ∈ F.val := by
      by_contra absent
      rw [expand_inactive F x a absent] at hi
      exact Finset.notMem_empty i hi
    have bActive : b ∈ F.val := by
      by_contra absent
      rw [expand_inactive F x b absent] at hj
      exact Finset.notMem_empty j hj
    let c := (activeVertex F).symm ⟨a, aActive⟩
    let d := (activeVertex F).symm ⟨b, bActive⟩
    have aEq : (activeVertex F c).val = a :=
      congrArg Subtype.val ((activeVertex F).apply_symm_apply ⟨a, aActive⟩)
    have bEq : (activeVertex F d).val = b :=
      congrArg Subtype.val ((activeVertex F).apply_symm_apply ⟨b, bActive⟩)
    have before : c < d := (activeVertex_lt_iff F c d).mpr (by rwa [aEq, bEq])
    rw [← aEq, expand_at_column] at hi
    rw [← bEq, expand_at_column] at hj
    exact x.property.2.1 c d before i hi j hj
  · intro s
    rw [← slotColumn_sum F (expandRaw F x) (expand_inactive F x) s]
    have sameCredit : (expandRaw F x).2 s = x.val.2 s := rfl
    simpa only [expand_at_column, sameCredit] using x.property.2.2.1 s

private noncomputable def expandColumns {n m : ℕ} (F : AllowedFace n) (x : FaceRounding m F) :
    SlotFaceTarget m F :=
  ⟨⟨expandRaw F x, ⟨F.val, F.property.1, expand_valid F x⟩⟩, expand_valid F x⟩

/-- Forget inactive slots, or fill them with the unique empty item interval. -/
noncomputable def slotFaceOrderIso {n m : ℕ} (F : AllowedFace n) :
    SlotFaceTarget m F ≃o FaceRounding m F := by
  let e : SlotFaceTarget m F ≃ FaceRounding m F :=
    { toFun := restrictColumns F
      invFun := expandColumns F
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · funext a
          change (expandRaw F (restrictColumns F x)).1 a = x.val.val.1 a
          by_cases active : a ∈ F.val
          · simp only [expandRaw, dite_eq_left active, restrictColumns, Equiv.apply_symm_apply]
          · rw [expand_inactive F (restrictColumns F x) a active, x.property.2.1 a active]
        · rfl
      right_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · funext c
          exact expand_at_column F x c
        · rfl }
  refine e.toOrderIso ?_ ?_
  · intro x y inside
    exact ⟨fun c => inside.1 (activeVertex F c).val, inside.2⟩
  · intro x y inside
    refine ⟨?_, inside.2⟩
    intro a
    change (expandRaw F x).1 a ⊆ (expandRaw F y).1 a
    by_cases active : a ∈ F.val
    · simp only [expandRaw, dite_eq_left active]
      exact inside.1 _
    · rw [expand_inactive F x a active, expand_inactive F y a active]


end FairDivision.BF.Addendum.ItemsThreeSlotFaceEquiv
