import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainGates

/-!
# Actual PURIFY-chain family for the manuscript's unary input array

There is one chain per `(coordinate, unary digit)`. Every satisfying
circuit assignment has at least `K - N*M` copy indices at which all
unary digits are pure. A pure root is copied unchanged to every leaf.
These are exactly the two purification properties used by the paper's
selection stage.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The `k`th values of the concrete chain trees. -/
def purifyChainFamilyCopies
    {N M q wires : ℕ}
    (stage : Fin N × Fin M → Fin (q + 1) → Fin wires)
    (leaf : Fin N × Fin M → Fin q → Fin wires)
    (value : Fin wires → PureValue) :
    Fin N × Fin M → Fin (q + 1) → PureValue :=
  numberedPurifyCopy
    (fun i => (purifyChainTree q (stage i) (leaf i)).values value)
    (q + 1)
    (by
      intro i
      simpa using purifyChainTree_leaves_length q (stage i) (leaf i))

/-- The actual finite gate family gives the paper's `K - NM` lower
bound on simultaneously pure copies. -/
theorem purifyChainFamily_goodCopies_card_ge
    {N M q wires gateCount : ℕ}
    (C : PureCircuit wires gateCount)
    (stage : Fin N × Fin M → Fin (q + 1) → Fin wires)
    (leaf : Fin N × Fin M → Fin q → Fin wires)
    (value : Fin wires → PureValue)
    (hvalue : C.IsSolution value)
    (hgate : ∀ i : Fin N × Fin M, ∀ g : Fin q,
      ∃ h : Fin gateCount,
        C.gate h = purifyChainGate (stage i) (leaf i) g) :
    (q + 1) - N * M ≤
      (goodPurificationCopies (q + 1)
        (purifyChainFamilyCopies stage leaf value)).card := by
  have hlen : ∀ i : Fin N × Fin M,
      (purifyChainTree q (stage i) (leaf i)).leaves.length =
        q + 1 := by
    intro i
    exact purifyChainTree_leaves_length q (stage i) (leaf i)
  have hgated : ∀ i : Fin N × Fin M,
      (purifyChainTree q (stage i) (leaf i)).Gated C := by
    intro i
    exact purifyChainTree_gated C (stage i) (leaf i) (hgate i)
  simpa [purifyChainFamilyCopies] using
    (PurifyNodeTree.circuitPurification_goodCopies_card_ge
      C value hvalue
      (fun i : Fin N × Fin M =>
        purifyChainTree q (stage i) (leaf i))
      hlen hgated)

/-- A pure unary root has the same value in every actual copy leaf. -/
theorem purifyChainFamily_copy_of_pureRoot
    {N M q wires gateCount : ℕ}
    (C : PureCircuit wires gateCount)
    (stage : Fin N × Fin M → Fin (q + 1) → Fin wires)
    (leaf : Fin N × Fin M → Fin q → Fin wires)
    (value : Fin wires → PureValue)
    (hvalue : C.IsSolution value)
    (hgate : ∀ i : Fin N × Fin M, ∀ g : Fin q,
      ∃ h : Fin gateCount,
        C.gate h = purifyChainGate (stage i) (leaf i) g)
    (i : Fin N × Fin M)
    (b : PureValue)
    (hb : b.IsPure)
    (hroot : value (stage i 0) = b)
    (k : Fin (q + 1)) :
    purifyChainFamilyCopies stage leaf value i k = b := by
  let tree := purifyChainTree q (stage i) (leaf i)
  have hvalid : (tree.values value).Valid :=
    PurifyNodeTree.values_valid C value hvalue tree
      (purifyChainTree_gated C (stage i) (leaf i) (hgate i))
  have hlen : (tree.values value).leaves.length = q + 1 := by
    simpa [tree] using
      purifyChainTree_leaves_length q (stage i) (leaf i)
  have hroot' : (tree.values value).root = b := by
    simpa [tree, purifyChainTree_root] using hroot
  exact (tree.values value).numberedCopy_eq_of_pure_root
    hvalid hlen b hb hroot' k

end FairDivision.FE.Hardness
