import Mathlib.Data.Finset.Card

/-! # Finite admissible rounding for the two-interval item theorem -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.AdmissibleRounding

variable {Item : Type*} [DecidableEq Item]

/-- The cardinality and support conditions shared by all roundings of one piece. -/
def IsAdmissible (baseSize : ℕ) (core partialItems items : Finset Item) : Prop :=
  (items.card = baseSize ∨ items.card = baseSize + 1) ∧
    core ⊆ items ∧ items ⊆ core ∪ partialItems

private theorem difference_subset {core partialItems source target : Finset Item}
    (hsource : source ⊆ core ∪ partialItems) (htarget : core ⊆ target) :
    source \ target ⊆ partialItems := by
  intro item hitem
  obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hitem
  exact (Finset.mem_union.mp (hsource hin)).resolve_left (fun hcore => hout (htarget hcore))

/-- Admissible roundings of the same piece differ by at most two items on each side. -/
theorem card_sdiff_le_two {baseSize : ℕ} {core partialItems left right : Finset Item}
  (hpartial : partialItems.card ≤ 4) (hleft : IsAdmissible baseSize core partialItems left)
  (hright : IsAdmissible baseSize core partialItems right) :
    (left \ right).card ≤ 2 ∧ (right \ left).card ≤ 2 := by
  have hdisjoint : Disjoint (left \ right) (right \ left) := by
    rw [Finset.disjoint_left]
    intro item hin hout
    exact (Finset.mem_sdiff.mp hin).2 (Finset.mem_sdiff.mp hout).1
  have htotal := Finset.card_le_card (Finset.union_subset
    (difference_subset hleft.2.2 hright.2.1) (difference_subset hright.2.2 hleft.2.1))
  rw [Finset.card_union_of_disjoint hdisjoint] at htotal
  have hleftCard := Finset.card_sdiff_add_card_inter left right
  have hrightCard := Finset.card_sdiff_add_card_inter right left
  rw [Finset.inter_comm right left] at hrightCard
  have hl := hleft.1
  have hr := hright.1
  omega

/-- A residual set after at most two deletions, with a size cap and a geometric restriction. -/
def IsDeletionWitness (cap : ℕ) (retained : Finset Item → Prop)
    (items residual : Finset Item) : Prop :=
  residual ⊆ items ∧ (items \ residual).card ≤ 2 ∧ residual.card ≤ cap ∧ retained residual

/-- Distinct admissible sets have a shared deletion witness when their intersection
satisfies the geometric restriction. -/
theorem inter_deletion_witnesses {baseSize cap : ℕ}
    {core partialItems left right : Finset Item}
    {retained : Finset Item → Prop}
  (hpartial : partialItems.card ≤ 4) (hleft : IsAdmissible baseSize core partialItems left)
  (hright : IsAdmissible baseSize core partialItems right) (hne : left ≠ right)
    (hleftSize : left.card ≤ cap + 1) (hrightSize : right.card ≤ cap + 1)
    (hretained : retained (left ∩ right)) :
    IsDeletionWitness cap retained left (left ∩ right) ∧
      IsDeletionWitness cap retained right (left ∩ right) := by
  have hleftSub : left ∩ right ⊆ left := Finset.inter_subset_left
  have hrightSub : left ∩ right ⊆ right := Finset.inter_subset_right
  have hcap : (left ∩ right).card ≤ cap := by
    by_contra! hlarge
    have hleftLe := Finset.card_le_card hleftSub
    have hrightLe := Finset.card_le_card hrightSub
    exact hne ((Finset.eq_of_subset_of_card_le hleftSub (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le hrightSub (by omega)))
  obtain ⟨hleftDiff, hrightDiff⟩ := card_sdiff_le_two hpartial hleft hright
  have hleftEq : left \ (left ∩ right) = left \ right := by
    ext item
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hrightEq : right \ (left ∩ right) = right \ left := by
    ext item
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  exact ⟨⟨hleftSub, hleftEq ▸ hleftDiff, hcap, hretained⟩,
    ⟨hrightSub, hrightEq ▸ hrightDiff, hcap, hretained⟩⟩

end FairDivision.BF.Addendum.AdmissibleRounding
