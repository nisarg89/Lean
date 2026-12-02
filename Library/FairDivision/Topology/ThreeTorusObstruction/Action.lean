import Mathlib

/-! Two half-turns and a third half-turn exchanging them on a three-torus. -/

set_option autoImplicit false

namespace FairDivision.Topology.ThreeTorusObstruction

/-- The three-torus of two unit-period child circles and the parent loop. The
parent coordinate has period two because its half-period exchanges parent groups. -/
abbrev ThreeTorus :=
  AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (2 : ℝ)

noncomputable def leftShift (x : ThreeTorus) : ThreeTorus :=
  (x.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), x.2)

noncomputable def rightShift (x : ThreeTorus) : ThreeTorus :=
  (x.1, x.2.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), x.2.2)

def parentShift (x : ThreeTorus) : ThreeTorus :=
  (x.2.1, x.1, x.2.2 + ((1 : ℝ) : AddCircle (2 : ℝ)))

def leftAction (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, -v 1, v 2]

def rightAction (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, -v 2]

def parentAction (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 0, v 2, v 1]

end FairDivision.Topology.ThreeTorusObstruction
