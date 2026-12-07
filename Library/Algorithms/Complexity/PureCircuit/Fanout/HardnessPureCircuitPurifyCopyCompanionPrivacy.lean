import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyCompanionPrivacy
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyCopyWire
import Mathlib.Data.Vector.Mem

/-!
# Numbered PURIFY copy wires avoid old companion wires

The numbered copies are the leaves of the actual finite PURIFY chain.
Every stage and leaf wire is separate from each old companion wire, so
no copy input fed to a Boolean label block can read a companion.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every leaf of the recursive named chain tree avoids a wire that
is distinct from all stage and leaf names. -/
theorem purifyChainTree_leaves_avoid
    {wires : ℕ}
    (q : ℕ)
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (shielded : Fin wires)
    (hstage : ∀ t, stage t ≠ shielded)
    (hleaf : ∀ t, leaf t ≠ shielded) :
    ∀ w ∈ (purifyChainTree q stage leaf).leaves,
      w ≠ shielded := by
  induction q  with
  | zero =>
      intro w hw
      have hw0 : w = stage 0 := by
        simpa [purifyChainTree, PurifyNodeTree.leaves] using hw
      subst w
      exact hstage 0
  | succ q ih =>
      intro w hw
      have hmem : w = leaf 0 ∨
          w ∈ (purifyChainTree q
            (fun t => stage t.succ)
            (fun t => leaf t.succ)).leaves := by
        simpa [purifyChainTree, PurifyNodeTree.leaves] using hw
      rcases hmem with hfirst | htail
      · subst w
        exact hleaf 0
      · exact ih (fun t => stage t.succ)
          (fun t => leaf t.succ)
          (fun t => hstage t.succ)
          (fun t => hleaf t.succ)
          w htail

/-- A concrete numbered copy wire avoids any shielded wire avoided
by every named chain stage and leaf. -/
theorem purifyChainCopyWire_ne_of_all_names_ne
    {q wires : ℕ}
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (shielded : Fin wires)
    (hstage : ∀ t, stage t ≠ shielded)
    (hleaf : ∀ t, leaf t ≠ shielded)
    (copy : Fin (q + 1)) :
    purifyChainCopyWire stage leaf copy ≠ shielded := by
  let named : List.Vector (Fin wires) (q + 1) :=
    ⟨(purifyChainTree q stage leaf).leaves,
      purifyChainTree_leaves_length q stage leaf⟩
  have hmem : purifyChainCopyWire stage leaf copy ∈
      (purifyChainTree q stage leaf).leaves := by
    simpa [purifyChainCopyWire, named] using
      (List.Vector.get_mem copy named)
  exact purifyChainTree_leaves_avoid q stage leaf shielded
    hstage hleaf _ hmem

/-- Every actual numbered copy input of the free-root/PURIFY circuit
is separate from every old companion wire. -/
theorem freePurifyCopyWire_ne_companion
    {N M q : ℕ}
    (input root : Fin N × Fin M)
    (copy : Fin (q + 1)) :
    freePurifyCopyWire input copy ≠
      purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeUnaryRootCompanion root)) := by
  exact purifyChainCopyWire_ne_of_all_names_ne
    (purifyChainStageWire freeUnaryRoot input)
    (purifyChainLeafWire input)
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeUnaryRootCompanion root)))
    (fun t => purifyChainStageWire_ne_old
      freeUnaryRoot (freeUnaryRootCompanion root)
      (fun j => (freeUnaryRootCompanion_ne_root root j).symm)
      input t)
    (fun t => purifyChainLeafWire_ne_old
      input t (freeUnaryRootCompanion root))
    copy

end FairDivision.FE.Hardness
