import FairDivision.Topology.ThreeTorusObstruction.Action
import BalancedFairDivision.Addendum.FourAgentTorusAssembly

/-! The three torus generators act by permutations of four allocation positions. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentObstructionModel

open FairDivision FourAgentTorusAssembly FairDivision.Topology.ThreeTorusObstruction

def leftPermutation : Equiv.Perm (Fin 4) := Equiv.swap 0 1

def rightPermutation : Equiv.Perm (Fin 4) := Equiv.swap 2 3

def parentPermutation : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- The pair mean difference and the two within-pair differences. -/
def differenceCoordinates (v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![v 0 + v 1 - v 2 - v 3, v 0 - v 1, v 2 - v 3]

/-- The three pointwise identities required of the torus-to-flag map. -/
def AllocationEquivariant {m : ℕ} (f : ThreeTorus → AllocationFlagRealization m) : Prop :=
  (∀ x, (f (leftShift x)).1 = relabelWeights (relabelAllocation leftPermutation) (f x).1) ∧
  (∀ x, (f (rightShift x)).1 = relabelWeights (relabelAllocation rightPermutation) (f x).1) ∧
  (∀ x, (f (parentShift x)).1 = relabelWeights (relabelAllocation parentPermutation) (f x).1)

end FairDivision.BF.Addendum.FourAgentObstructionModel
