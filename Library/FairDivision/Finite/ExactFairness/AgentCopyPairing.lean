import FairDivision.Finite.ExactFairness.CopySignPartition

/-!
# Price-ordered pairing of one agent's item copies

Each sign list is paired consecutively. Its optional last entry joins
the other sign-list remainders, which are paired once more. Thus one
agent has at most one copy remaining after all its own pairings.
-/

set_option autoImplicit false

namespace FairDivision

abbrev CopyVertex (m : ℕ) := Fin m × Bool
abbrev CopyPair (m : ℕ) := CopyVertex m × CopyVertex m

noncomputable def positivePricePairing {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    List (CopyPair m) × Option (CopyVertex m) :=
  consecutivePairing (positiveCopyList A B p i)

noncomputable def negativePricePairing {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    List (CopyPair m) × Option (CopyVertex m) :=
  consecutivePairing (negativeCopyList A B p i)

noncomputable def zeroPricePairing {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    List (CopyPair m) × Option (CopyVertex m) :=
  consecutivePairing (zeroCopyList A B p i)

/-- At most three sign-list leftovers before the agent's final pairing. -/
noncomputable def agentSignRemainders {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    List (CopyVertex m) :=
  (positivePricePairing A B p i).2.toList ++
    (negativePricePairing A B p i).2.toList ++
    (zeroPricePairing A B p i).2.toList

/-- All complete pairs formed within one agent. -/
noncomputable def agentPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    List (CopyPair m) :=
  (positivePricePairing A B p i).1 ++
    (negativePricePairing A B p i).1 ++
    (zeroPricePairing A B p i).1 ++
    (consecutivePairing (agentSignRemainders A B p i)).1

/-- The one possible item copy left after the agent's own pairing. -/
noncomputable def agentPriceRemainder {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    Option (CopyVertex m) :=
  (consecutivePairing (agentSignRemainders A B p i)).2

/-- Pairing preserves the agent's sign-list entries, up to moving the
three sign-list remainders to the end. -/
theorem flatten_agentPricePairs {n m : ℕ}
    (A B : Fin m → Fin n) (p : Fin m → ℝ) (i : Fin n) :
    flattenPairs (agentPricePairs A B p i) ++
      (agentPriceRemainder A B p i).toList =
    flattenPairs (positivePricePairing A B p i).1 ++
      flattenPairs (negativePricePairing A B p i).1 ++
      flattenPairs (zeroPricePairing A B p i).1 ++
      agentSignRemainders A B p i := by
  have h := flatten_consecutivePairing (agentSignRemainders A B p i)
  simp only [agentPricePairs, agentPriceRemainder,
    flattenPairs, List.flatMap_append, List.append_assoc]
  simpa [flattenPairs, List.append_assoc] using h

end FairDivision
