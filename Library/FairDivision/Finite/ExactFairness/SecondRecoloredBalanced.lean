import FairDivision.Finite.ExactFairness.RecoloredBalanced

/-!
# Balancedness of the complementary recolored allocation
-/

set_option autoImplicit false

namespace FairDivision

/-- The complement color gives the second recoloring. -/
theorem firstRecoloring_complement_eq_second {n m : ℕ}
    (A B : Allocation n m) (C : Finset (CopyVertex m)) :
    firstRecoloring A B (Finset.univ \ C) = secondRecoloring A B C := by
  funext g
  by_cases h : (g, false) ∈ C
  · simp [firstRecoloring, secondRecoloring, h]
  · simp [firstRecoloring, secondRecoloring, h]

/-- The second color also yields a balanced allocation. -/
theorem secondRecoloring_balanced {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (hA : IsBalanced A) (hB : IsBalanced B)
    (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∉ C)).card = 1)
    (hPair : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∉ C)).card = 1) :
    IsBalanced (secondRecoloring A B C) := by
  classical
  let D : Finset (CopyVertex m) := Finset.univ \ C
  have hItemD : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ D)).card = 1 := by
    intro g
    simpa [D] using hItem g
  have hPairD : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ D)).card = 1 := by
    intro j
    simpa [D] using hPair j
  rw [← firstRecoloring_complement_eq_second A B C]
  exact firstRecoloring_balanced A B p hA hB D hItemD hPairD

end FairDivision
