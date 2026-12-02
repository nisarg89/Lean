import BalancedFairDivision.Addendum.FourAgentTorusAssembly

/-! The three generators on the torus and on four position coordinates. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentObstructionModel

open FairDivision FourAgentTorusAssembly

noncomputable def leftShift (x : ThreeTorus) : ThreeTorus :=
  (x.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), x.2)

noncomputable def rightShift (x : ThreeTorus) : ThreeTorus :=
  (x.1, x.2.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), x.2.2)

def parentShift (x : ThreeTorus) : ThreeTorus :=
  (x.2.1, x.1, x.2.2 + ((1 : ℝ) : AddCircle (2 : ℝ)))

def leftPermutation : Equiv.Perm (Fin 4) := Equiv.swap 0 1

def rightPermutation : Equiv.Perm (Fin 4) := Equiv.swap 2 3

def parentPermutation : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- The pair mean difference and the two within-pair differences. -/
def differenceCoordinates (v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![v 0 + v 1 - v 2 - v 3, v 0 - v 1, v 2 - v 3]

def leftAction (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, -v 1, v 2]

def rightAction (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, -v 2]

def parentAction (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 0, v 2, v 1]

/-- The three pointwise identities required of the torus-to-flag map. -/
def AllocationEquivariant {m : ℕ} (f : ThreeTorus → AllocationFlagRealization m) : Prop :=
  (∀ x, (f (leftShift x)).1 = relabelWeights (relabelAllocation leftPermutation) (f x).1) ∧
  (∀ x, (f (rightShift x)).1 = relabelWeights (relabelAllocation rightPermutation) (f x).1) ∧
  (∀ x, (f (parentShift x)).1 = relabelWeights (relabelAllocation parentPermutation) (f x).1)

end FairDivision.BF.Addendum.FourAgentObstructionModel
