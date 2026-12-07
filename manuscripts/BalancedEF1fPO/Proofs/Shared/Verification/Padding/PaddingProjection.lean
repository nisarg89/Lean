import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingData
import BalancedEF1fPO.Proofs.Shared.Verification.Padding.PaddingTransportation
import FairDivision.Definitions

/-!
# Projection through zero-valued padding

The original items occupy the left summand of the padded finite index. The
right summand consists of universally zero-valued dummy items. This module
records the set and value identities needed to delete the dummies afterward.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Keep the original items belonging to a padded item set. -/
def projectPaddedSet {n m : ℕ}
    (S : Finset (Fin (m + dummyCount n m))) : Finset (Fin m) :=
  Finset.univ.filter (fun g => Fin.castAdd (dummyCount n m) g ∈ S)

@[simp] theorem mem_projectPaddedSet {n m : ℕ}
    (S : Finset (Fin (m + dummyCount n m))) (g : Fin m) :
    g ∈ projectPaddedSet S ↔ Fin.castAdd (dummyCount n m) g ∈ S := by
  simp [projectPaddedSet]

/-- Projection cannot increase the number of items in a set. -/
theorem projectPaddedSet_card_le {n m : ℕ}
    (S : Finset (Fin (m + dummyCount n m))) :
    (projectPaddedSet S).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (Fin.castAdd (dummyCount n m))
  · intro g hg
    exact (mem_projectPaddedSet S g).mp hg
  · exact (Fin.castAdd_injective m (dummyCount n m)).injOn

/-- Set projection commutes with the removal operation. -/
theorem projectPaddedSet_sdiff {n m : ℕ}
    (S T : Finset (Fin (m + dummyCount n m))) :
    projectPaddedSet (S \ T) = projectPaddedSet S \ projectPaddedSet T := by
  ext g
  simp

/-- The projected bundle consists precisely of original items from the
padded bundle. -/
theorem projectPaddedSet_bundle {n m : ℕ}
    (A : Allocation n (m + dummyCount n m)) (i : Fin n) :
    projectPaddedSet (bundle A i) = bundle (projectPaddedAllocation A) i := by
  ext g
  constructor
  · intro hg
    have hp : Fin.castAdd (dummyCount n m) g ∈ bundle A i :=
      (mem_projectPaddedSet (bundle A i) g).mp hg
    have ha : A (Fin.castAdd (dummyCount n m) g) = i :=
      (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, ha⟩
  · intro hg
    have ha : A (Fin.castAdd (dummyCount n m) g) = i :=
      (Finset.mem_filter.mp hg).2
    apply (mem_projectPaddedSet (bundle A i) g).mpr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩

/-- Dummy items contribute zero: every padded set has the value of its
projected original-item set. -/
theorem paddedValue_projectPaddedSet {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n)
    (S : Finset (Fin (m + dummyCount n m))) :
    (∑ g ∈ S, paddedValue v i g) =
      ∑ g ∈ projectPaddedSet S, v i g := by
  classical
  let d := dummyCount n m
  have hsplit :
      (∑ g : Fin (m + d), if g ∈ S then paddedValue v i g else 0) =
        (∑ g : Fin m, if Fin.castAdd d g ∈ S then v i g else 0) := by
    rw [Fin.sum_univ_add]
    simp [paddedValue, d]
  calc
    (∑ g ∈ S, paddedValue v i g) =
        ∑ g : Fin (m + d), if g ∈ S then paddedValue v i g else 0 := by
          calc
            (∑ g ∈ S, paddedValue v i g) =
                ∑ g ∈ Finset.univ.filter (fun g => g ∈ S),
                  paddedValue v i g := by simp
            _ = ∑ g : Fin (m + d),
                  if g ∈ S then paddedValue v i g else 0 := by
                    rw [Finset.sum_filter]
    _ = ∑ g : Fin m, if Fin.castAdd d g ∈ S then v i g else 0 := hsplit
    _ = ∑ g ∈ projectPaddedSet S, v i g := by
          simp [projectPaddedSet, d, Finset.sum_ite]

end FairDivision.FE
