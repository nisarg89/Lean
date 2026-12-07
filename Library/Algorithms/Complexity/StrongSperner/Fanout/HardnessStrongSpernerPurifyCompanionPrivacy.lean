import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreeRootCompanionPrivacy
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainCompanionPrivacy
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreePurifyAssembly

/-!
# Private unary companions after the actual PURIFY chains

The free-root two-NOT cycles are the only gates naming their companion
wires. The all-input PURIFY chains read roots and fresh continuation
wires and emit fresh leaves, so the same privacy holds in the complete
preliminary purification array.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- In the concrete free-root/PURIFY circuit, the old companion of
input `i` occurs only in its two original NOT gates. -/
theorem freePurifyCircuit_companion_private
    {N M q : ℕ}
    (i : Fin N × Fin M)
    (g : Fin ((11 + (N * M) * 2) + (N * M) * q))
    (hmem : purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeUnaryRootCompanion i)) ∈
      ((freePurifyCircuit N M q).gate g).inputs ∪
        ((freePurifyCircuit N M q).gate g).outputs) :
    g = purifyChainGateCode
        (11 + (N * M) * 2) N M q
        (.inl (freeRootGateCode N M (.inr (i, false)))) ∨
      g = purifyChainGateCode
        (11 + (N * M) * 2) N M q
        (.inl (freeRootGateCode N M (.inr (i, true)))) := by
  exact purifyChainRawCircuit_companion_private
    (freeRootBaseCircuit N M)
    freeUnaryRoot freeUnaryRootCompanion
    (fun j => freeRootGateCode N M (.inr (j, false)))
    (fun j => freeRootGateCode N M (.inr (j, true)))
    (fun j k => (freeUnaryRootCompanion_ne_root k j).symm)
    (fun j gate h => freeRootBaseCircuit_companion_private j gate h)
    i g hmem

end FairDivision.FE.Hardness
