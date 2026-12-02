import BalancedFairDivision.Addendum.FourAgentGridLabeling
import BalancedFairDivision.Addendum.FourAgentParity

/-! An equivariant map from the four-agent torus to its target has a zero. -/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.BF.Addendum.FourAgentObstruction

open FourAgentTorusAssembly FourAgentObstructionModel FourAgentParityModel

/-- The two independent child signs and the parent swap force a zero. -/
theorem torus_equivariant_zero (f : C(ThreeTorus, Fin 3 → ℝ))
    (hleft : ∀ x, f (leftShift x) = leftAction (f x))
    (hright : ∀ x, f (rightShift x) = rightAction (f x))
    (hparent : ∀ x, f (parentShift x) = parentAction (f x)) :
    ∃ x, f x = 0 := by
  by_contra! h
  obtain ⟨N, g, hN, hc, hb⟩ := exists_grid_labeling f h hleft hright hparent
  exact no_compatible_labeling N hN g hc hb

end FairDivision.BF.Addendum.FourAgentObstruction
