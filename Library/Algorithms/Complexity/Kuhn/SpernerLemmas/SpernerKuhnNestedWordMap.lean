import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordDecode

/-!
# Total word lift of a nested-state transition

A partial mathematical transition is made total on the fixed Boolean-word
universe. Rejected words and failed transitions self-loop; a successful
transition returns the canonical encoding of its target. This generic lift
is independent of any particular Sperner door-selection algorithm and does
not establish a polynomial-time implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Lift a partial nested-state transition to a total fixed-word map. -/
def liftKuhnRecursiveStateMap {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (w : EOLWord (kuhnNestedWordBits n q)) :
    EOLWord (kuhnNestedWordBits n q) :=
  match kuhnRecursiveStateFromWord? w with
  | none => w
  | some s =>
      match step s with
      | none => w
      | some t => kuhnRecursiveStateWord t

/-- Every malformed or noncanonical word is a self-loop. -/
theorem liftKuhnRecursiveStateMap_rejected {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (w : EOLWord (kuhnNestedWordBits n q))
    (hw : kuhnRecursiveStateFromWord? w = none) :
    liftKuhnRecursiveStateMap step w = w := by
  simp [liftKuhnRecursiveStateMap, hw]

/-- A failed transition self-loops on an accepted word. -/
theorem liftKuhnRecursiveStateMap_failed {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (w : EOLWord (kuhnNestedWordBits n q))
    (s : KuhnRecursiveState n q)
    (hw : kuhnRecursiveStateFromWord? w = some s)
    (hs : step s = none) :
    liftKuhnRecursiveStateMap step w = w := by
  simp [liftKuhnRecursiveStateMap, hw, hs]

/-- A successful transition returns its exact canonical target word. -/
theorem liftKuhnRecursiveStateMap_success {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (w : EOLWord (kuhnNestedWordBits n q))
    (s t : KuhnRecursiveState n q)
    (hw : kuhnRecursiveStateFromWord? w = some s)
    (hs : step s = some t) :
    liftKuhnRecursiveStateMap step w = kuhnRecursiveStateWord t := by
  simp [liftKuhnRecursiveStateMap, hw, hs]

/-- A successful output parses to the specified target state. -/
theorem liftKuhnRecursiveStateMap_success_parses {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (w : EOLWord (kuhnNestedWordBits n q))
    (s t : KuhnRecursiveState n q)
    (hw : kuhnRecursiveStateFromWord? w = some s)
    (hs : step s = some t) :
    kuhnRecursiveStateFromWord? (liftKuhnRecursiveStateMap step w) = some t := by
  rw [liftKuhnRecursiveStateMap_success step w s t hw hs]
  exact kuhnRecursiveStateFromWord?_encode t

end FairDivision.FE
