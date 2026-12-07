import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPurificationCopies

/-!
# PURIFY trees embedded in a finite Pure-Circuit

The reduction's tree nodes are actual wire indices. If every branch is one
of the circuit's PURIFY gates, any circuit solution induces a valid valued
PURIFY tree. This connects the abstract Purification Lemma to the finite
gate-list source relation; construction and size of those gate lists remain
separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A PURIFY tree whose nodes are named wires of a finite circuit. -/
inductive PurifyNodeTree (n : ℕ) where
  | leaf (wire : Fin n)
  | branch (wire : Fin n) (left right : PurifyNodeTree n)
  deriving Repr

namespace PurifyNodeTree

variable {n gates : ℕ}

/-- The wire at the root. -/
def root : PurifyNodeTree n → Fin n
  | .leaf u => u
  | .branch u _ _ => u

/-- The leaf wire names in copy order. -/
def leaves : PurifyNodeTree n → List (Fin n)
  | .leaf u => [u]
  | .branch _ l r => l.leaves ++ r.leaves

/-- Values induced on the tree by a circuit assignment. -/
def values (x : Fin n → PureValue) : PurifyNodeTree n → PurifyTree
  | .leaf u => .leaf (x u)
  | .branch u l r => .branch (x u) (l.values x) (r.values x)

@[simp] theorem values_root (t : PurifyNodeTree n) (x : Fin n → PureValue) :
    (t.values x).root = x t.root := by
  cases t <;> rfl

@[simp] theorem values_leaves (t : PurifyNodeTree n) (x : Fin n → PureValue) :
    (t.values x).leaves = t.leaves.map x := by
  induction t with
  | leaf u => rfl
  | branch u l r ihl ihr =>
      simp [values, leaves, PurifyTree.leaves, ihl, ihr]

/-- Each branch is an actual PURIFY gate of the circuit. -/
def Gated (C : PureCircuit n gates) : PurifyNodeTree n → Prop
  | .leaf _ => True
  | .branch u l r =>
      (∃ g : Fin gates, C.gate g = .purify u l.root r.root) ∧
      l.Gated C ∧ r.Gated C

/-- Every satisfying circuit assignment induces a valid valued tree. -/
theorem values_valid (C : PureCircuit n gates) (x : Fin n → PureValue)
    (hsol : C.IsSolution x) (t : PurifyNodeTree n) (hgate : t.Gated C) :
    (t.values x).Valid := by
  induction t with
  | leaf u =>
      trivial
  | branch u l r ihl ihr =>
      obtain ⟨⟨g, hg⟩, hl, hr⟩ := hgate
      have hrel : PurifyRelation (x u) (x l.root) (x r.root) :=
        (purifyRelation_iff_gate u l.root r.root x).mpr (by
          simpa [hg] using hsol g)
      change PurifyRelation (x u) ((l.values x).root) ((r.values x).root) ∧
        (l.values x).Valid ∧ (r.values x).Valid
      exact ⟨by simpa using hrel, ihl hl, ihr hr⟩

/-- The value tree has the same number of leaves as the wire-name tree. -/
def valuedLeafLengths {α : Type*} [Fintype α]
    (trees : α → PurifyNodeTree n) (x : Fin n → PureValue)
    {K : ℕ} (hlen : ∀ i, (trees i).leaves.length = K) :
    ∀ i, ((trees i).values x).leaves.length = K := by
  intro i
  simpa using hlen i

/-- DFHM's good-copy count for actual circuit PURIFY gates, before the
other stages of the hardness construction are added. -/
theorem circuitPurification_goodCopies_card_ge {α : Type*} [Fintype α]
    (C : PureCircuit n gates) (x : Fin n → PureValue)
    (hsol : C.IsSolution x) (trees : α → PurifyNodeTree n)
    {K : ℕ} (hlen : ∀ i, (trees i).leaves.length = K)
    (hgate : ∀ i, (trees i).Gated C) :
    K - Fintype.card α ≤
      (goodPurificationCopies K
        (numberedPurifyCopy (fun i => (trees i).values x) K
          (valuedLeafLengths trees x hlen))).card := by
  apply validPurifyTrees_goodCopies_card_ge
  intro i
  exact values_valid C x hsol (trees i) (hgate i)

end PurifyNodeTree
end FairDivision.FE.Hardness
