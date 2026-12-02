import BalancedFairDivision.Addendum.ThreeAgentExceptionalCone

/-! In the fixed five-run word, the four cut owners form the existing square. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeExceptionalOwners

/-- The square labels list the two outer cuts, then the two inner cuts. -/
def cutOrder : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3

def normalizedAllowed : Fin 4 → Finset (Fin 3) := ![{1,0},{0,2},{2,0},{0,1}]

theorem normalized_square_words : ∀ owners : Fin 4 → Fin 3,
    (∀ i, owners i ∈ normalizedAllowed i) →
    (Finset.univ.filter fun i => owners i = 1).card = 1 →
    (Finset.univ.filter fun i => owners i = 2).card = 1 →
    ∃ outer inner : Fin 2, ∀ i : Fin 4, owners (cutOrder i) =
      ThreeAgentExceptionalCone.squareOwner outer inner i.castSucc := by
  decide +kernel


end FairDivision.BF.Addendum.SmallThreeExceptionalOwners
