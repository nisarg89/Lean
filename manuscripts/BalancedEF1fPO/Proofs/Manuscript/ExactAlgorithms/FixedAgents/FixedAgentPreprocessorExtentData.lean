import Lax808846Proofs.Imp

/-!
# Physical array extents for ordinary product preprocessing

This exact six-array extent definition is moved unchanged from
`FixedAgentFullPreprocessorPhysicalRAM`, which imports this module.
The runtime-agent source program uses the same initialization data.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exactly the source and destination rational-array fields are
preallocated to the valuation-table coordinate count. -/
def fixedAgentPreprocessorExtent (N : ℕ) (a : String) : ℕ :=
  if a ∈ ["fe.reference.s", "fe.reference.n",
      "fe.reference.d", "fe.scaled.s",
      "fe.scaled.n", "fe.scaled.d"] then N else 0

end FairDivision.FE
