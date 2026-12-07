import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutSemantics
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPorts

/-!
# One PURIFY comb per old wire

DFHM Appendix A.2 Step 1 uses a binary PURIFY tree with one leaf per
consumer. We use the right-comb shape on a list of input occurrences and
add one final sink leaf. The list itself can later be obtained from the
Mathlib sigma-fiber equivalence in `HardnessPureCircuitFanoutPorts`.

This module proves the exact leaf list, gate count, and semantic copy
property for a named comb. The global allocation of collision-free names
and concatenation of all comb gates with the raw gates remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PurifyNodeTree

/-- Number of PURIFY branches in a named tree. -/
def branchCount {m : ℕ} : PurifyNodeTree m → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + l.branchCount + r.branchCount

end PurifyNodeTree

namespace FanoutComb

/-- A right-comb of PURIFY gates indexed by the remaining occurrence list.
The branch at `a :: tail` consumes `root (a :: tail)` and produces the
occurrence leaf `leaf a` and next root `root tail`. With an empty list,
`root []` is the unique sink leaf. -/
def named {α : Type*} {m : ℕ}
    (root : List α → Fin m) (leaf : α → Fin m) :
    List α → PurifyNodeTree m
  | [] => .leaf (root [])
  | a :: tail =>
      .branch (root (a :: tail)) (.leaf (leaf a))
        (named root leaf tail)

@[simp] theorem named_root {α : Type*} {m : ℕ}
    (root : List α → Fin m) (leaf : α → Fin m) (occ : List α) :
    (named root leaf occ).root = root occ := by
  cases occ <;> rfl

/-- Every occurrence has one leaf and the comb has one extra sink leaf. -/
theorem named_leaves {α : Type*} {m : ℕ}
    (root : List α → Fin m) (leaf : α → Fin m) (occ : List α) :
    (named root leaf occ).leaves = occ.map leaf ++ [root []] := by
  induction occ with
  | nil => simp [named, PurifyNodeTree.leaves]
  | cons a tail ih =>
      simp [named, PurifyNodeTree.leaves, ih]

/-- The comb adds exactly one PURIFY gate per old input occurrence. -/
theorem named_branchCount {α : Type*} {m : ℕ}
    (root : List α → Fin m) (leaf : α → Fin m) (occ : List α) :
    (named root leaf occ).branchCount = occ.length := by
  induction occ with
  | nil => rfl
  | cons a tail ih =>
      simp [named, PurifyNodeTree.branchCount, ih, Nat.add_comm]

/-- The exact branch gates needed by one named comb: one obligation
for each suffix `a :: tail` of this occurrence list, and no obligations
for unrelated keys or lists. -/
def BranchesPresent {α : Type*} {m gates : ℕ}
    (C : PureCircuit m gates)
    (root : List α → Fin m) (leaf : α → Fin m) : List α → Prop
  | [] => True
  | a :: tail =>
      (∃ g : Fin gates,
        C.gate g = .purify (root (a :: tail)) (leaf a) (root tail)) ∧
      BranchesPresent C root leaf tail

/-- Exactly the listed branch gates make the named PURIFY comb gated. -/
theorem named_gated {α : Type*} {m gates : ℕ}
    (C : PureCircuit m gates)
    (root : List α → Fin m) (leaf : α → Fin m)
    (occ : List α) :
    BranchesPresent C root leaf occ → (named root leaf occ).Gated C := by
  induction occ with
  | nil => intro _; trivial
  | cons a tail ih =>
      intro hbranch
      obtain ⟨hhere, htail⟩ := hbranch
      have hhere' : ∃ g : Fin gates,
          C.gate g = .purify (root (a :: tail)) (leaf a)
            (named root leaf tail).root := by
        simpa only [named_root] using hhere
      exact ⟨hhere', trivial, ih htail⟩

/-- A satisfying assignment preserves a pure old wire at every named
occurrence leaf, even when the old wire had arbitrarily many consumers. -/
theorem leaf_eq_of_pure_root {α : Type*} {m gates : ℕ}
    (C : PureCircuit m gates) (x : Fin m → PureValue)
    (hx : C.IsSolution x)
    (root : List α → Fin m) (leaf : α → Fin m)
    (occ : List α)
    (hbranch : BranchesPresent C root leaf occ) (a : α) (ha : a ∈ occ)
    (hpure : (x (root occ)).IsPure) :
    x (leaf a) = x (root occ) := by
  have hmem : leaf a ∈ (named root leaf occ).leaves := by
    rw [named_leaves]
    exact List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have hgated := named_gated C root leaf occ hbranch
  have hpure' : (x (named root leaf occ).root).IsPure := by
    simpa [named_root] using hpure
  have h := PurifyNodeTree.leaf_eq_of_pure_root
    C x hx (named root leaf occ) hgated (leaf a) hmem hpure'
  simpa [named_root] using h

end FanoutComb
end FairDivision.FE.Hardness
