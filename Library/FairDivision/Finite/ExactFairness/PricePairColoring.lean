import FairDivision.Finite.ExactFairness.PricePairEquiv
import FairDivision.Finite.ExactFairness.TwoPairColoring

/-!
# Simultaneously splitting item-copy and price-pair classes

The two partitions of item copies each have two vertices per class.
The Birkhoff transversal colors every item pair and every price pair
with one copy of each color.
-/

set_option autoImplicit false

namespace FairDivision

/-- Every item has two copies. -/
theorem itemCopy_fiber_card (m : ℕ) (i : Fin m) :
    ((Finset.univ : Finset (CopyVertex m)).filter
      (fun x => x.1 = i)).card = 2 := by
  classical
  convert pairClass_fiber_card (Equiv.refl (CopyVertex m) :
    Fin m × Bool ≃ CopyVertex m) i using 1
  congr 1

/-- The item partition and the price-pair partition admit a common
red/blue splitting. -/
theorem exists_pricePair_coloring {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) :
    ∃ C : Finset (CopyVertex m),
      (∀ i : Fin m,
        ((Finset.univ : Finset (CopyVertex m)).filter
          (fun x => x.1 = i ∧ x ∈ C)).card = 1 ∧
        ((Finset.univ : Finset (CopyVertex m)).filter
          (fun x => x.1 = i ∧ x ∉ C)).card = 1) ∧
      (∀ j : Fin m,
        ((Finset.univ : Finset (CopyVertex m)).filter
          (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1 ∧
        ((Finset.univ : Finset (CopyVertex m)).filter
          (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∉ C)).card = 1) := by
  classical
  exact exists_twoPair_coloring
    (fun x : CopyVertex m => x.1)
    (pairClass (pricePairEquiv A B p))
    (itemCopy_fiber_card m)
    (pricePairClass_fiber_card A B p)

end FairDivision
