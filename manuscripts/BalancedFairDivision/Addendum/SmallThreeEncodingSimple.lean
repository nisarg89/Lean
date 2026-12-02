import BalancedFairDivision.Addendum.SmallThreeWholePartial
import BalancedFairDivision.Addendum.SmallThreeRoundingReflect
import BalancedFairDivision.Addendum.SmallThreeEncodingArithmetic

/-! In the equal-size case with at most three partial items all roundings form a clique. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision SmallAgentFlag SmallThreeGridModel SmallThreeRoundingWeights
open ThreeAgentRoundingClassification

theorem classifier_oneClose_lift {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    (a b : Assignment (partialItems hm F).card) :
    ThreeAgentRoundingClassification.oneClose a b = true ↔
      OneClose (liftOwners hcover a) (liftOwners hcover b) := by
  rw [classifier_oneClose_iff]
  simp only [OneClose, lift_bundle_sdiff_card]

private theorem filter_owner_sdiff {l : ℕ} (a b : Assignment l) (s : Fin 3) :
    (Finset.univ.filter fun i => a i = s) \ (Finset.univ.filter fun i => b i = s) =
      (Finset.univ.filter fun i => a i = s ∧ b i ≠ s) := by
  ext i
  simp

theorem roundingFace_small_clique {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (hrem : m % 3 = 0)
    (hcard : (partialItems hm F).card ≤ 3) :
    ∀ A B, RoundsFace hm F A → RoundsFace hm F B → OneClose A B := by
  intro A B hA hB
  obtain ⟨a, rfl⟩ := rounds_lift_surjective hcover hA
  obtain ⟨b, rfl⟩ := rounds_lift_surjective hcover hB
  intro s
  have ha : (bundle (liftOwners hcover a) s).card = m / 3 := by
    simpa only [upperSize, hrem, ite_true, Nat.add_zero, or_self] using hA.1 s
  have hb : (bundle (liftOwners hcover b) s).card = m / 3 := by
    simpa only [upperSize, hrem, ite_true, Nat.add_zero, or_self] using hB.1 s
  rw [lift_bundle_card] at ha hb
  let aSet := Finset.univ.filter fun i : Fin (partialItems hm F).card => a i = s
  let bSet := Finset.univ.filter fun i : Fin (partialItems hm F).card => b i = s
  have equal : aSet.card = bSet.card := by
    change _ + aSet.card = _ at ha
    change _ + bSet.card = _ at hb
    omega
  have hU : (Finset.univ : Finset (Fin (partialItems hm F).card)).card ≤ 3 := by simpa using hcard
  rw [lift_bundle_sdiff_card, lift_bundle_sdiff_card,
    ← filter_owner_sdiff a b, ← filter_owner_sdiff b a]
  exact ⟨card_sdiff_le_one_of_le_three (Finset.subset_univ _) (Finset.subset_univ _) equal hU,
    card_sdiff_le_one_of_le_three (Finset.subset_univ _) (Finset.subset_univ _) equal.symm hU⟩

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
