import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreePurifyAssembly
import Mathlib.Data.Vector.Basic

/-!
# Actual wire address of each numbered purification copy

The abstract copy value used by the selection proof is the value on
a concrete leaf wire of the finite PURIFY tree. The leaf address is
obtained by indexing the tree's finite wire list; no choice of a pure
branch is needed.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The exact finite wire address of one numbered chain leaf. -/
def purifyChainCopyWire
    {q wires : ℕ}
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (copy : Fin (q + 1)) : Fin wires :=
  List.Vector.get
    (⟨(purifyChainTree q stage leaf).leaves,
        purifyChainTree_leaves_length q stage leaf⟩ :
      List.Vector (Fin wires) (q + 1)) copy

/-- Evaluating the named leaf wire is exactly the semantic numbered
copy value used in the good-copy proof. -/
theorem purifyChainCopyWire_value
    {N M q wires : ℕ}
    (stage : Fin N × Fin M → Fin (q + 1) → Fin wires)
    (leaf : Fin N × Fin M → Fin q → Fin wires)
    (value : Fin wires → PureValue)
    (i : Fin N × Fin M)
    (copy : Fin (q + 1)) :
    value (purifyChainCopyWire (stage i) (leaf i) copy) =
      purifyChainFamilyCopies stage leaf value i copy := by
  let named : List.Vector (Fin wires) (q + 1) :=
    ⟨(purifyChainTree q (stage i) (leaf i)).leaves,
      purifyChainTree_leaves_length q (stage i) (leaf i)⟩
  have hmap := List.Vector.get_map named value copy
  simpa [purifyChainCopyWire, purifyChainFamilyCopies,
    numberedPurifyCopy, named, List.Vector.map,
    PurifyNodeTree.values_leaves] using hmap.symm

/-- For the full free-root assembly, the selected input of copy `k`
is a concrete old wire of its source circuit. -/
def freePurifyCopyWire
    {N M q : ℕ}
    (i : Fin N × Fin M)
    (copy : Fin (q + 1)) :
    Fin (((12 + (N * M) * 2) + (N * M) * (q * 2))) :=
  purifyChainCopyWire
    (purifyChainStageWire freeUnaryRoot i)
    (purifyChainLeafWire i) copy

/-- The full assembly's copy-value function is evaluation of that
actual selected wire. -/
theorem freePurifyCopyWire_value
    {N M q : ℕ}
    (value : Fin
      ((12 + (N * M) * 2) + (N * M) * (q * 2)) → PureValue)
    (i : Fin N × Fin M)
    (copy : Fin (q + 1)) :
    value (freePurifyCopyWire i copy) =
      purifyChainFamilyCopies
        (purifyChainStageWire freeUnaryRoot)
        purifyChainLeafWire value i copy := by
  exact purifyChainCopyWire_value
    (purifyChainStageWire freeUnaryRoot)
    purifyChainLeafWire value i copy

end FairDivision.FE.Hardness
