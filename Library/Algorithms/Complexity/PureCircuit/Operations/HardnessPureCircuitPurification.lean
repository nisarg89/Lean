import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource

/-!
# The PURIFY-tree invariant in the Pure-Circuit source reduction

This is the local combinatorial heart of DFHM's Purification Lemma: a tree
of PURIFY gates has at most one garbage-valued leaf. If its root is pure,
every leaf is pure. The later StrongSperner reduction will instantiate these
abstract trees with numbered nodes of its concrete circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The three-valued relation imposed by one PURIFY gate. -/
def PurifyRelation (input left right : PureValue) : Prop :=
  (left.IsPure ∨ right.IsPure) ∧
  (input = .zero → left = .zero ∧ right = .zero) ∧
  (input = .one → left = .one ∧ right = .one)

/-- The abstract relation is exactly the source circuit's gate semantics. -/
theorem purifyRelation_iff_gate {n : ℕ} (u v w : Fin n)
    (x : Fin n → PureValue) :
    PurifyRelation (x u) (x v) (x w) ↔
      (PureGate.purify u v w).IsSatisfied x := by
  rfl

/-- A full binary tree whose leaves are valued circuit nodes. Mathlib's
`BinaryTree` has unvalued `nil` leaves, so this paper-specific shape keeps
every PURIFY output available at the leaves. -/
inductive PurifyTree where
  | leaf (value : PureValue)
  | branch (value : PureValue) (left right : PurifyTree)
  deriving Repr

namespace PurifyTree

/-- Value at the root of a purification tree. -/
def root : PurifyTree → PureValue
  | .leaf v => v
  | .branch v _ _ => v

/-- Every internal node satisfies its PURIFY relation. -/
def Valid : PurifyTree → Prop
  | .leaf _ => True
  | .branch v l r =>
      PurifyRelation v l.root r.root ∧ l.Valid ∧ r.Valid

/-- Number of leaves with garbage value. -/
def badLeafCount : PurifyTree → ℕ
  | .leaf .garbage => 1
  | .leaf _ => 0
  | .branch _ l r => l.badLeafCount + r.badLeafCount

/-- A pure root forces every descendant leaf to be pure. -/
theorem badLeafCount_zero_of_pure (t : PurifyTree)
    (ht : t.Valid) (hp : t.root.IsPure) :
    t.badLeafCount = 0 := by
  induction t with
  | leaf v =>
      cases v <;> simp [root, badLeafCount, PureValue.IsPure] at hp ⊢
  | branch v l r ihl ihr =>
      obtain ⟨hrel, hl, hr⟩ := ht
      have hchildren : l.root.IsPure ∧ r.root.IsPure := by
        rcases hp with hzero | hone
        · obtain ⟨hvl, hvr⟩ := hrel.2.1 hzero
          exact ⟨Or.inl hvl, Or.inl hvr⟩
        · obtain ⟨hvl, hvr⟩ := hrel.2.2 hone
          exact ⟨Or.inr hvl, Or.inr hvr⟩
      have hleft := ihl hl hchildren.1
      have hright := ihr hr hchildren.2
      simp [badLeafCount, hleft, hright]

/-- Every leaf carries the indicated value. This expresses the second,
value-preserving clause of the manuscript's Purification Lemma. -/
def AllLeavesEqual : PurifyTree → PureValue → Prop
  | .leaf v, b => v = b
  | .branch _ l r, b => l.AllLeavesEqual b ∧ r.AllLeavesEqual b

/-- A pure value at any tree root propagates unchanged to every leaf below it. -/
theorem allLeavesEqual_of_pure_root (t : PurifyTree) :
    ∀ b : PureValue, t.Valid → b.IsPure → t.root = b → t.AllLeavesEqual b := by
  induction t with
  | leaf v =>
      intro b ht hb hroot
      simpa [root, AllLeavesEqual] using hroot
  | branch v l r ihl ihr =>
      intro b ht hb hroot
      obtain ⟨hrel, hl, hr⟩ := ht
      have hvb : v = b := by simpa [root] using hroot
      change l.AllLeavesEqual b ∧ r.AllLeavesEqual b
      rcases hb with hb0 | hb1
      · obtain ⟨hcl, hcr⟩ := hrel.2.1 (hvb.trans hb0)
        exact ⟨ihl b hl (Or.inl hb0) (hcl.trans hb0.symm),
          ihr b hr (Or.inl hb0) (hcr.trans hb0.symm)⟩
      · obtain ⟨hcl, hcr⟩ := hrel.2.2 (hvb.trans hb1)
        exact ⟨ihl b hl (Or.inr hb1) (hcl.trans hb1.symm),
          ihr b hr (Or.inr hb1) (hcr.trans hb1.symm)⟩

/-- The leaves in left-to-right order, for assigning the copy indices `Fin K`. -/
def leaves : PurifyTree → List PureValue
  | .leaf v => [v]
  | .branch _ l r => l.leaves ++ r.leaves

/-- Membership in the leaf list interprets the recursive all-leaves predicate. -/
theorem allLeavesEqual_mem (t : PurifyTree) :
    ∀ (b v : PureValue), t.AllLeavesEqual b → v ∈ t.leaves → v = b := by
  induction t with
  | leaf x =>
      intro b v heq hv
      simp only [leaves, List.mem_singleton] at hv
      simpa [AllLeavesEqual, hv] using heq
  | branch x l r ihl ihr =>
      intro b v heq hv
      obtain ⟨hl, hr⟩ := heq
      simp only [leaves, List.mem_append] at hv
      rcases hv with hv | hv
      · exact ihl b v hl hv
      · exact ihr b v hr hv

/-- The structural bad-leaf count agrees with Mathlib's list count. -/
theorem badLeafCount_eq_count_garbage (t : PurifyTree) :
    t.badLeafCount = t.leaves.count .garbage := by
  induction t with
  | leaf v =>
      cases v <;> simp [badLeafCount, leaves, PureValue.IsPure]
  | branch v l r ihl ihr =>
      simp [badLeafCount, leaves, List.count_append, ihl, ihr]

/-- At most one leaf of a valid PURIFY tree can have a garbage value. -/
theorem badLeafCount_le_one (t : PurifyTree) (ht : t.Valid) :
    t.badLeafCount ≤ 1 := by
  induction t with
  | leaf v =>
      cases v <;> simp [badLeafCount]
  | branch v l r ihl ihr =>
      obtain ⟨hrel, hl, hr⟩ := ht
      have hleft := ihl hl
      have hright := ihr hr
      rcases hrel.1 with hpureL | hpureR
      · have hz := badLeafCount_zero_of_pure l hl hpureL
        simp only [badLeafCount, hz, zero_add]
        exact hright
      · have hz := badLeafCount_zero_of_pure r hr hpureR
        simp only [badLeafCount, hz, add_zero]
        exact hleft

end PurifyTree
end FairDivision.FE.Hardness
