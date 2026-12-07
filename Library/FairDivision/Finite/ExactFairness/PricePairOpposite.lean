import FairDivision.Finite.ExactFairness.PricePairEndpoints
import FairDivision.Finite.ExactFairness.TwoPairColorOpposite

/-!
# Opposite colors for each item and each sorted price pair
-/

set_option autoImplicit false

namespace FairDivision

/-- A one-color-per-item coloring assigns opposite colors to the two
copies of each original item. -/
theorem itemCopy_colors_opposite {m : ℕ}
    (C : Finset (CopyVertex m))
    (hC : ∀ i : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = i ∧ x ∈ C)).card = 1)
    (g : Fin m) :
    ((g, false) ∈ C) ↔ ((g, true) ∉ C) := by
  have hclass :
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (Equiv.refl (CopyVertex m)) x = g ∧ x ∈ C)).card = 1 := by
    convert hC g using 1
    congr 1
  simpa [pairClass] using pairClass_color_opposite
    (Equiv.refl (CopyVertex m) : Fin m × Bool ≃ CopyVertex m) C g hclass

/-- A one-color-per-price-pair coloring assigns opposite colors to the
explicit pair endpoints. -/
theorem pricePair_colors_opposite {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1)
    (j : Fin m) :
    (((allPricePairs A B p)[j.val]'(by
      simpa [allPricePairs_length] using j.isLt)).1 ∈ C) ↔
    (((allPricePairs A B p)[j.val]'(by
      simpa [allPricePairs_length] using j.isLt)).2 ∉ C) := by
  simpa only [pricePairEquiv_apply_false, pricePairEquiv_apply_true] using
    pairClass_color_opposite (pricePairEquiv A B p) C j (hC j)

/-- Every listed price pair has endpoints of opposite colors. -/
theorem allPricePairs_colors_opposite {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ)
    (C : Finset (CopyVertex m))
    (hC : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1)
    (q : CopyPair m) (hq : q ∈ allPricePairs A B p) :
    (q.1 ∈ C) ↔ (q.2 ∉ C) := by
  obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq
  let j : Fin m := ⟨k, by simpa [allPricePairs_length] using hk⟩
  have h := pricePair_colors_opposite A B p C hC j
  simpa [j, hqk] using h

end FairDivision
