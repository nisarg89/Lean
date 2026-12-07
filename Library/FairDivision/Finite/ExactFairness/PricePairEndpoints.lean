import FairDivision.Finite.ExactFairness.PricePairColoring

/-!
# The two endpoints of a price pair belong to the same class

This connects the explicit sorted-list construction to the abstract
Birkhoff coloring partition.
-/

set_option autoImplicit false

namespace FairDivision

/-- The first endpoint of listed price pair `j` has class `j`. -/
theorem pricePair_left_class {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (j : Fin m) :
    pairClass (pricePairEquiv A B p)
      ((allPricePairs A B p)[j.val]'(by
        simpa [allPricePairs_length] using j.isLt)).1 = j := by
  rw [← pricePairEquiv_apply_false]
  simp [pairClass]

/-- The second endpoint of listed price pair `j` has class `j`. -/
theorem pricePair_right_class {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (j : Fin m) :
    pairClass (pricePairEquiv A B p)
      ((allPricePairs A B p)[j.val]'(by
        simpa [allPricePairs_length] using j.isLt)).2 = j := by
  rw [← pricePairEquiv_apply_true]
  simp [pairClass]

/-- The endpoints of one price pair are distinct. -/
theorem pricePair_endpoints_ne {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (j : Fin m) :
    ((allPricePairs A B p)[j.val]'(by
      simpa [allPricePairs_length] using j.isLt)).1 ≠
    ((allPricePairs A B p)[j.val]'(by
      simpa [allPricePairs_length] using j.isLt)).2 := by
  rw [← pricePairEquiv_apply_false, ← pricePairEquiv_apply_true]
  intro h
  have := (pricePairEquiv A B p).injective h
  exact Bool.false_ne_true (congrArg Prod.snd this)

end FairDivision
