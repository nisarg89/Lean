import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitIndexedPurification
import Mathlib.Tactic

/-!
# Finite PURIFY gate chain with numbered copies

A chain with `q` PURIFY gates has `q + 1` leaves: each gate emits one
copy leaf and passes its other output to the next gate, with the final
continuation as the last copy. This is a concrete tree shape for the
manuscript's purification stage. The existing checked tree lemma then
bounds the number of impure copies by one per input wire.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual PURIFY gate at stage `g`. -/
def purifyChainGate
    {q wires : ℕ}
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (g : Fin q) : PureGate wires :=
  .purify (stage g.castSucc) (leaf g) (stage g.succ)

/-- The finite rooted tree named by those stage and leaf wires. -/
def purifyChainTree
    {wires : ℕ} :
    (q : ℕ) →
    (stage : Fin (q + 1) → Fin wires) →
    (leaf : Fin q → Fin wires) →
    PurifyNodeTree wires
  | 0, stage, _ => .leaf (stage 0)
  | q + 1, stage, leaf =>
      .branch (stage 0) (.leaf (leaf 0))
        (purifyChainTree q
          (fun j => stage j.succ)
          (fun j => leaf j.succ))

/-- The tree root is the first stage wire. -/
theorem purifyChainTree_root
    {q wires : ℕ}
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires) :
    (purifyChainTree q stage leaf).root = stage 0 := by
  cases q <;> rfl

/-- The chain has exactly one more leaf than gates. -/
theorem purifyChainTree_leaves_length
    {wires : ℕ}
    (q : ℕ)
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires) :
    (purifyChainTree q stage leaf).leaves.length = q + 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simpa [purifyChainTree, PurifyNodeTree.leaves] using
        congrArg Nat.succ
          (ih (fun j => stage j.succ)
            (fun j => leaf j.succ))

/-- If every named chain gate appears in the finite source circuit,
the named tree is `Gated` by that circuit. -/
theorem purifyChainTree_gated
    {q wires gateCount : ℕ}
    (C : PureCircuit wires gateCount)
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (hgate : ∀ g : Fin q,
      ∃ h : Fin gateCount,
        C.gate h = purifyChainGate stage leaf g) :
    (purifyChainTree q stage leaf).Gated C := by
  induction q with
  | zero =>
      trivial
  | succ q ih =>
      change
        (∃ h : Fin gateCount,
          C.gate h =
            .purify (stage 0) (leaf 0)
              (purifyChainTree q
                (fun j => stage j.succ)
                (fun j => leaf j.succ)).root) ∧
        (PurifyNodeTree.leaf (leaf 0)).Gated C ∧
        (purifyChainTree q
          (fun j => stage j.succ)
          (fun j => leaf j.succ)).Gated C
      have hfirst := hgate 0
      have htail : ∀ g : Fin q,
          ∃ h : Fin gateCount,
            C.gate h =
              purifyChainGate
                (fun j => stage j.succ)
                (fun j => leaf j.succ) g := by
        intro g
        simpa [purifyChainGate] using hgate g.succ
      exact ⟨by simpa [purifyChainTree_root,
          purifyChainGate] using hfirst,
        trivial, ih _ _ htail⟩

/-- Every solution of a circuit containing this actual chain has at
most one impure numbered copy. -/
theorem purifyChainTree_badCopies_card_le_one
    {q wires gateCount : ℕ}
    (C : PureCircuit wires gateCount)
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (value : Fin wires → PureValue)
    (hvalue : C.IsSolution value)
    (hgate : ∀ g : Fin q,
      ∃ h : Fin gateCount,
        C.gate h = purifyChainGate stage leaf g) :
    (Finset.univ.filter (fun k : Fin (q + 1) =>
      ¬ (List.Vector.get
        (⟨(purifyChainTree q stage leaf).leaves.map value,
          by simpa using purifyChainTree_leaves_length q stage leaf⟩ :
          List.Vector PureValue (q + 1)) k).IsPure)).card ≤ 1 := by
  let tree := purifyChainTree q stage leaf
  have hvalid : (tree.values value).Valid :=
    PurifyNodeTree.values_valid C value hvalue tree
      (purifyChainTree_gated C stage leaf hgate)
  have hlen : (tree.values value).leaves.length = q + 1 := by
    simpa [tree] using purifyChainTree_leaves_length q stage leaf
  simpa [tree, PurifyNodeTree.values_leaves] using
    (tree.values value).badCopies_card_le_one hvalid hlen

end FairDivision.FE.Hardness
