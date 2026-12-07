import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutLookup
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSemantics
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutComb

/-!
# The PURIFY tree induced by an actual fanout path

Unlike a tree named by arbitrary list suffixes, this right-comb takes its
current input wire as an explicit accumulator. At each occurrence it emits
one PURIFY gate with the dedicated leaf and continuation tags. Its branch
premise ranges only over the actual edges of the finite path, so the tagged
gate array can supply it with exactly one gate per occurrence.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutPathTree

variable {α : Type*} {m : ℕ}

/-- A right-comb whose current root is supplied explicitly. -/
def tree (leaf cont : α → Fin m) :
    Fin m → List α → PurifyNodeTree m
  | input, [] => .leaf input
  | input, a :: tail =>
      .branch input (.leaf (leaf a)) (tree leaf cont (cont a) tail)

@[simp] theorem tree_root (leaf cont : α → Fin m)
    (input : Fin m) (occ : List α) :
    (tree leaf cont input occ).root = input := by
  cases occ <;> rfl

/-- The final sink is the terminal continuation of the path. -/
theorem tree_leaves (leaf cont : α → Fin m)
    (input : Fin m) (occ : List α) :
    (tree leaf cont input occ).leaves =
      occ.map leaf ++ [FanoutPath.terminal input cont occ] := by
  induction occ generalizing input with
  | nil => rfl
  | cons a tail ih =>
      simp [tree, PurifyNodeTree.leaves, ih, FanoutPath.terminal]

/-- The path tree adds exactly one PURIFY branch per occurrence. -/
theorem tree_branchCount (leaf cont : α → Fin m)
    (input : Fin m) (occ : List α) :
    (tree leaf cont input occ).branchCount = occ.length := by
  induction occ generalizing input with
  | nil => rfl
  | cons a tail ih =>
      simp [tree, PurifyNodeTree.branchCount, ih, Nat.add_comm]

/-- Actual gates on the path edges make the full PURIFY tree gated. -/
theorem tree_gated {gates : ℕ} (C : PureCircuit m gates)
    (leaf cont : α → Fin m) (input : Fin m) (occ : List α) :
    (∀ a wire, (a, wire) ∈ FanoutPath.edges input cont occ →
      ∃ g : Fin gates, C.gate g = .purify wire (leaf a) (cont a)) →
    (tree leaf cont input occ).Gated C := by
  induction occ generalizing input with
  | nil =>
      intro _
      trivial
  | cons a tail ih =>
      intro hgate
      have hhead : ∃ g : Fin gates,
          C.gate g = .purify input (leaf a) (cont a) :=
        hgate a input (by simp [FanoutPath.edges])
      have htail : ∀ b wire,
          (b, wire) ∈ FanoutPath.edges (cont a) cont tail →
            ∃ g : Fin gates, C.gate g = .purify wire (leaf b) (cont b) := by
        intro b wire hmem
        exact hgate b wire (by simp [FanoutPath.edges, hmem])
      refine ⟨?_, trivial, ih (input := cont a) htail⟩
      change ∃ g : Fin gates,
        C.gate g = .purify input (leaf a) (tree leaf cont (cont a) tail).root
      rw [tree_root]
      exact hhead

/-- Every named occurrence leaf preserves a pure original root in a
solution of the expanded circuit. -/
theorem leaf_eq_of_pure_root {gates : ℕ}
    (C : PureCircuit m gates) (x : Fin m → PureValue)
    (hx : C.IsSolution x)
    (leaf cont : α → Fin m) (input : Fin m) (occ : List α)
    (hgate : ∀ a wire,
      (a, wire) ∈ FanoutPath.edges input cont occ →
        ∃ g : Fin gates, C.gate g = .purify wire (leaf a) (cont a))
    (a : α) (ha : a ∈ occ)
    (hpure : (x input).IsPure) :
    x (leaf a) = x input := by
  have hmem : leaf a ∈ (tree leaf cont input occ).leaves := by
    rw [tree_leaves]
    exact List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have hgated := tree_gated C leaf cont input occ hgate
  have hpure' : (x (tree leaf cont input occ).root).IsPure := by
    simpa [tree_root] using hpure
  have heq := PurifyNodeTree.leaf_eq_of_pure_root
    C x hx (tree leaf cont input occ) hgated (leaf a) hmem hpure'
  simpa [tree_root] using heq

end FanoutPathTree
end FairDivision.FE.Hardness
