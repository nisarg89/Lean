import FairDivision.Finite.ExactFairness.SelectedCopy
import FairDivision.Finite.ExactFairness.AgentColorCounts
import Mathlib.Data.Finset.Card

/-!
# Bundle cardinalities of the first recolored allocation

Each local pair contributes one selected copy to its owner. At most
one unmatched copy can add one more item to that owner's bundle.
-/

set_option autoImplicit false

namespace FairDivision

/-- The number of selected copies owned by `i` is their list count. -/
theorem selected_owned_card_eq_countP {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m)) (i : Fin n) :
    ((ownedItemCopies A B i).filter (· ∈ C)).card =
      (agentCopyList A B p i).countP (· ∈ C) := by
  classical
  have hset : (agentCopyList A B p i).toFinset =
      ownedItemCopies A B i := by
    ext x
    simpa using mem_agentCopyList A B p i x
  rw [← hset]
  exact (agentCopyList_nodup A B p i).card_eq_countP

/-- The first recolored bundle has one item per local agent pair,
plus its selected unmatched copy if there is one. -/
theorem firstRecoloring_bundle_card {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (hPair : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1)
    (i : Fin n) :
    (assignmentFiber (firstRecoloring A B C) i).card =
      (agentPricePairs A B p i).length +
        (agentPriceRemainder A B p i).toList.countP (· ∈ C) := by
  have hset := selected_owned_eq_image A B C hItem i
  have hcard : ((ownedItemCopies A B i).filter (· ∈ C)).card =
      (assignmentFiber (firstRecoloring A B C) i).card := by
    rw [hset]
    exact Finset.card_image_of_injective _ (selectedCopy_injective C)
  rw [← hcard, selected_owned_card_eq_countP A B p C i]
  exact agentCopyList_countP_mem A B p C hPair i

end FairDivision
