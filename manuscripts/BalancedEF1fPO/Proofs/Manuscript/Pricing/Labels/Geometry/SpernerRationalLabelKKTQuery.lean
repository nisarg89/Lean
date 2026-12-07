import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalLabelQuery
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTRealSelected

/-!
# Concrete rational KKT and slot outputs as one FE label query

A finite active-set certificate for the instance-derived selected-price QP
and a feasible signed-slot maximum are enough to construct the exact
rational label query. The selected real dual is identified by the separate
KKT cast theorem. Producing these finite certificates in polynomial time
and proving the slot/prefix identity remain open.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Assemble the manuscript's exact rational query from a concrete QP KKT
certificate and an optimal integral signed-slot assignment. -/
def spernerRationalLabelQueryOfKKT {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ : ℚ) (w : Fin n → ℚ)
    (hlam : 0 ≤ lam)
    (y : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (slots : SpernerSignedSlotAssignment n m)
    (hslots : slots.Feasible y.price)
    (hmax : ∀ T : SpernerSignedSlotAssignment n m,
      T.Feasible y.price →
      spernerSignedSlotScore v (spernerRationalWeight n rho w)
        y.price eps T ≤
      spernerSignedSlotScore v (spernerRationalWeight n rho w)
        y.price eps slots) :
    SpernerRationalLabelQuery v rho eps lam M₀ w :=
  { dual := y
    dualOptimal := SpernerRationalQPKKT.optimal_rational
      v rho M₀ lam w y hlam cert
    slots := slots
    slotsFeasible := hslots
    slotsMax := hmax }

end FairDivision.FE
