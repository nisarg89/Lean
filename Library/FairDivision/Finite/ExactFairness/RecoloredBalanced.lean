import FairDivision.Finite.ExactFairness.RecoloredCard
import FairDivision.Finite.Fractional

/-!
# Balancedness of the recolored allocations

The two original bundle sizes bound the number of copies owned by
an agent. The color split changes the half-count by at most one.
-/

set_option autoImplicit false

namespace FairDivision

/-- The first color yields a balanced allocation. -/
theorem firstRecoloring_balanced {n m : ℕ}
    (A B : Allocation n m) (p : Fin m → ℝ)
    (hA : IsBalanced A) (hB : IsBalanced B)
    (C : Finset (CopyVertex m))
    (hItem : ∀ g : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => x.1 = g ∧ x ∈ C)).card = 1)
    (hPair : ∀ j : Fin m,
      ((Finset.univ : Finset (CopyVertex m)).filter
        (fun x => pairClass (pricePairEquiv A B p) x = j ∧ x ∈ C)).card = 1) :
    IsBalanced (firstRecoloring A B C) := by
  intro i
  let r := m / n
  let k := (agentPricePairs A B p i).length
  let rem := (agentPriceRemainder A B p i).toList.length
  let sel := (agentPriceRemainder A B p i).toList.countP (· ∈ C)
  have hsum : 2 * k + rem =
      (bundle A i).card + (bundle B i).card := by
    simpa [k, rem, bundle, assignmentFiber] using
      agentPricePairs_card A B p i
  have hrem : rem ≤ 1 := Option.length_toList_le
  have hsel : sel ≤ rem := List.countP_le_length
  have hfirst : (bundle (firstRecoloring A B C) i).card = k + sel := by
    simpa [bundle, assignmentFiber, k, sel] using
      firstRecoloring_bundle_card A B p C hItem hPair i
  have hAcard := hA i
  have hBcard := hB i
  have hupper : upperSize n m ≤ r + 1 := by
    simp [upperSize, r]
    split_ifs <;> omega
  by_cases hmod : m % n = 0
  · have heq : upperSize n m = r := by simp [upperSize, hmod, r]
    rw [heq] at hAcard hBcard
    change (bundle (firstRecoloring A B C) i).card = r ∨
      (bundle (firstRecoloring A B C) i).card = upperSize n m
    left
    omega
  · have heq : upperSize n m = r + 1 := by simp [upperSize, hmod, r]
    rw [heq] at hAcard hBcard
    change (bundle (firstRecoloring A B C) i).card = r ∨
      (bundle (firstRecoloring A B C) i).card = upperSize n m
    rw [heq]
    omega

end FairDivision
