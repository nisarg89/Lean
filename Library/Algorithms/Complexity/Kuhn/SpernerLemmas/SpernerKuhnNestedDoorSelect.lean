import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRawRouting
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorSelect

/-!
# Local incoming and outgoing doors on nested Kuhn cells

For the directed graph, positive raw ordinary doors enter their cells and
negative raw ordinary doors leave them. The unique 1D source boundary door
is positive. These finite scans are exact mathematical selectors; their
polynomial Boolean implementations remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Select the unique positive ordinary door of a nested cell, if any. -/
def KuhnNestedColoring.incomingDoor? {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnNestedCell n q) :
    Option (Fin (s.1.val + 2)) :=
  kuhnPositiveDoor? (C.color s.1).color s.2

/-- Select the unique negative ordinary door of a nested cell, if any. -/
def KuhnNestedColoring.outgoingDoor? {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnNestedCell n q) :
    Option (Fin (s.1.val + 2)) :=
  kuhnNegativeDoor? (C.color s.1).color s.2

/-- A selected incoming door has positive raw incidence. -/
theorem KuhnNestedColoring.incomingDoor?_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnNestedCell n q)
    (m : Fin (s.1.val + 2))
    (h : C.incomingDoor? s = some m) :
    0 < C.rawSignedPort ⟨s.1, (s.2, m)⟩ :=
  kuhnPositiveDoor?_sound (C.color s.1).color s.2 m h

/-- A selected outgoing door has negative raw incidence. -/
theorem KuhnNestedColoring.outgoingDoor?_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnNestedCell n q)
    (m : Fin (s.1.val + 2))
    (h : C.outgoingDoor? s = some m) :
    C.rawSignedPort ⟨s.1, (s.2, m)⟩ < 0 :=
  kuhnNegativeDoor?_sound (C.color s.1).color s.2 m h

/-- Every positive ordinary door is the selected incoming door. -/
theorem KuhnNestedColoring.incomingDoor?_complete {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnNestedCell n q)
    (m : Fin (s.1.val + 2))
    (h : 0 < C.rawSignedPort ⟨s.1, (s.2, m)⟩) :
    C.incomingDoor? s = some m :=
  kuhnPositiveDoor?_of_positive (C.color s.1).color s.2 m h

/-- Every negative ordinary door is the selected outgoing door. -/
theorem KuhnNestedColoring.outgoingDoor?_complete {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnNestedCell n q)
    (m : Fin (s.1.val + 2))
    (h : C.rawSignedPort ⟨s.1, (s.2, m)⟩ < 0) :
    C.outgoingDoor? s = some m :=
  kuhnNegativeDoor?_of_negative (C.color s.1).color s.2 m h

end FairDivision.FE
