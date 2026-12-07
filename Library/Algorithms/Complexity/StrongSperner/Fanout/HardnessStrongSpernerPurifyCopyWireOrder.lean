import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyCopyWire
import Mathlib.Data.Vector.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Explicit order of the numbered PURIFY copy wires

The finite tree's first `q` leaves are the fresh leaves of gates
`0,...,q-1`; its final leaf is the last continuation wire. This
identifies the semantic finite-vector selector with an address formula
suitable for a fixed RAM input-map writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyCopyWireOrder

/-- The leaf list of a chain is its gate-leaf list followed by its
last continuation wire. -/
theorem purifyChainTree_leaves_order
    {q wires : ℕ}
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires) :
    (purifyChainTree q stage leaf).leaves =
      List.ofFn (Fin.snoc (α := fun _ => Fin wires) leaf (stage (Fin.last q))) := by
  have snocList {l : ℕ} (f : Fin l → Fin wires) (z : Fin wires) :
      List.ofFn (Fin.snoc (α := fun _ => Fin wires) f z) = (List.ofFn f).concat z := by
    rw [List.ofFn_succ']
    simp
  induction q with
  | zero => rw [snocList]; simp [purifyChainTree, PurifyNodeTree.leaves]
  | succ q ih =>
    simp only [purifyChainTree, PurifyNodeTree.leaves]
    rw [ih, snocList, snocList, List.ofFn_succ (f := leaf)]
    rfl

/-- The mathematical selector is a direct finite tuple lookup, with
no tree traversal remaining in its value. -/
theorem purifyChainCopyWire_eq_snoc
    {q wires : ℕ}
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (copy : Fin (q + 1)) :
    purifyChainCopyWire stage leaf copy =
      Fin.snoc (α := fun _ => Fin wires) leaf (stage (Fin.last q)) copy := by
  let tuple := Fin.snoc (α := fun _ => Fin wires) leaf (stage (Fin.last q))
  have e : (⟨(purifyChainTree q stage leaf).leaves,
      purifyChainTree_leaves_length q stage leaf⟩ : List.Vector (Fin wires) (q+1)) = List.Vector.ofFn tuple := by
    apply Subtype.ext
    change (purifyChainTree q stage leaf).leaves = (List.Vector.ofFn tuple).toList
    rw [List.Vector.toList_ofFn]
    exact purifyChainTree_leaves_order stage leaf
  exact (congrArg (fun v : List.Vector (Fin wires) (q+1) => v.get copy) e).trans (List.Vector.get_ofFn _ _)

/-- The first `q` numbered copies are gate leaves; the last copy is
the final continuation. -/
theorem purifyChainCopyWire_eq_branch
    {q wires : ℕ}
    (stage : Fin (q + 1) → Fin wires)
    (leaf : Fin q → Fin wires)
    (copy : Fin (q + 1)) :
    purifyChainCopyWire stage leaf copy =
      if h : copy.val < q then
        leaf ⟨copy.val, h⟩
      else stage (Fin.last q) := by
  rw [purifyChainCopyWire_eq_snoc]
  by_cases h : copy.val < q <;> simp [Fin.snoc, h] <;> rfl

/-- The exact copied unary input is either a fresh PURIFY leaf or the
last continuation wire, both with constructive finite addresses. -/
theorem freePurifyCopyWire_eq_branch
    {N M q : ℕ}
    (i : Fin N × Fin M)
    (copy : Fin (q + 1)) :
    freePurifyCopyWire i copy =
      if h : copy.val < q then
        purifyChainLeafWire i ⟨copy.val, h⟩
      else
        purifyChainStageWire freeUnaryRoot i
          (Fin.last q) := by
  exact purifyChainCopyWire_eq_branch
    (purifyChainStageWire freeUnaryRoot i)
    (purifyChainLeafWire i) copy

end StrongSpernerPurifyCopyWireOrder
end FairDivision.FE.Hardness
