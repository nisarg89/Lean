import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitPurification
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Vector.Mem

/-!
# The good-copy count in the Pure-Circuit purification stage

This instantiates Mathlib's finite-set union bound with the paper's family
of PURIFY trees. The input hypothesis is the per-tree conclusion of the
Purification Lemma; a later circuit-indexing module will derive it from
`PurifyTree.badLeafCount_le_one` for each concrete tree.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Finset

instance (v : PureValue) : Decidable v.IsPure := by
  unfold PureValue.IsPure
  infer_instance

/-- Numbering a valid PURIFY tree's leaves by `Fin K` makes at most one
copy impure. The cardinality bridge is Mathlib's vector counting theorem. -/
theorem PurifyTree.badCopies_card_le_one (t : PurifyTree) (ht : t.Valid)
    {K : ℕ} (hlen : t.leaves.length = K) :
    (Finset.univ.filter (fun k : Fin K =>
      ¬ (List.Vector.get (⟨t.leaves, hlen⟩ : List.Vector PureValue K) k).IsPure)).card ≤ 1 := by
  classical
  let vec : List.Vector PureValue K := ⟨t.leaves, hlen⟩
  have hset :
      (Finset.univ.filter (fun k : Fin K => ¬ (vec.get k).IsPure)) =
        Finset.univ.filter (fun k : Fin K => vec.get k = .garbage) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : vec.get k <;> simp [PureValue.IsPure, h]
  change (Finset.univ.filter (fun k : Fin K => ¬ (vec.get k).IsPure)).card ≤ 1
  calc
    _ = (Finset.univ.filter (fun k : Fin K => vec.get k = .garbage)).card :=
      congrArg Finset.card hset
    _ = vec.toList.count .garbage :=
      Fin.card_filter_univ_eq_vector_get_eq_count .garbage vec
    _ = t.badLeafCount := by
      simpa [vec] using t.badLeafCount_eq_count_garbage.symm
    _ ≤ 1 := t.badLeafCount_le_one ht

/-- The second clause of DFHM's Purification Lemma: a pure root fixes
every numbered copy to that same bit. -/
theorem PurifyTree.numberedCopy_eq_of_pure_root (t : PurifyTree)
    (ht : t.Valid) {K : ℕ} (hlen : t.leaves.length = K)
    (b : PureValue) (hb : b.IsPure) (hroot : t.root = b) (k : Fin K) :
    (List.Vector.get (⟨t.leaves, hlen⟩ : List.Vector PureValue K) k) = b := by
  let vec : List.Vector PureValue K := ⟨t.leaves, hlen⟩
  have hall := t.allLeavesEqual_of_pure_root b ht hb hroot
  have hmem : vec.get k ∈ t.leaves := by
    simpa [vec] using (List.Vector.get_mem k vec)
  exact t.allLeavesEqual_mem b (vec.get k) hall hmem

/-- Copies for which every wire in the purification-stage input array is pure. -/
def goodPurificationCopies {α : Type*} [Fintype α] (K : ℕ)
    (copy : α → Fin K → PureValue) : Finset (Fin K) :=
  Finset.univ.filter (fun k => ∀ i, (copy i k).IsPure)

/-- Union bound for the purification stage: if each input wire has at most
one impure copy, at most one copy per input wire can fail to be good. -/
theorem goodPurificationCopies_card_ge {α : Type*} [Fintype α] (K : ℕ)
    (copy : α → Fin K → PureValue)
    (hwire : ∀ i : α,
      (Finset.univ.filter (fun k : Fin K => ¬ (copy i k).IsPure)).card ≤ 1) :
    K - Fintype.card α ≤ (goodPurificationCopies K copy).card := by
  classical
  let bad : α → Finset (Fin K) :=
    fun i => Finset.univ.filter (fun k => ¬ (copy i k).IsPure)
  let badAll : Finset (Fin K) :=
    Finset.univ.filter (fun k => ¬ ∀ i, (copy i k).IsPure)
  have hsubset : badAll ⊆ Finset.univ.biUnion bad := by
    intro k hk
    simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] at hk
    obtain ⟨i, hi⟩ := hk
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bad,
      Finset.mem_filter] at *
    exact ⟨i, hi⟩
  have hbad : badAll.card ≤ Fintype.card α := by
    calc
      badAll.card ≤ (Finset.univ.biUnion bad).card := Finset.card_le_card hsubset
      _ ≤ (Finset.univ : Finset α).card * 1 :=
        Finset.card_biUnion_le_card_mul _ _ 1 (by
          intro i hi
          simpa [bad] using hwire i)
      _ = Fintype.card α := by simp
  have hpart : (goodPurificationCopies K copy).card + badAll.card = K := by
    simpa [goodPurificationCopies, badAll] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin K)))
        (p := fun k => ∀ i, (copy i k).IsPure))
  omega

/-- There is a good copy whenever the number of copies exceeds the
number of input wires. -/
theorem goodPurificationCopies_nonempty {α : Type*} [Fintype α] (K : ℕ)
    (copy : α → Fin K → PureValue)
    (hmore : Fintype.card α < K)
    (hwire : ∀ i : α,
      (Finset.univ.filter (fun k : Fin K => ¬ (copy i k).IsPure)).card ≤ 1) :
    (goodPurificationCopies K copy).Nonempty := by
  have hcard := goodPurificationCopies_card_ge K copy hwire
  have hpos : 0 < K - Fintype.card α := Nat.sub_pos_of_lt hmore
  exact Finset.card_pos.mp (lt_of_lt_of_le hpos hcard)

/-- The `k`th leaf of each valid PURIFY tree is its `k`th copy. -/
def numberedPurifyCopy {α : Type*} [Fintype α]
    (trees : α → PurifyTree) (K : ℕ)
    (hlen : ∀ i, (trees i).leaves.length = K) :
    α → Fin K → PureValue :=
  fun i k => (List.Vector.get (⟨(trees i).leaves, hlen i⟩ : List.Vector PureValue K) k)

/-- The first clause of DFHM's Purification Lemma for a family of actual
valid PURIFY trees with `K` numbered leaves each. -/
theorem validPurifyTrees_goodCopies_card_ge {α : Type*} [Fintype α]
    (trees : α → PurifyTree) (K : ℕ)
    (hlen : ∀ i, (trees i).leaves.length = K)
    (ht : ∀ i, (trees i).Valid) :
    K - Fintype.card α ≤
      (goodPurificationCopies K (numberedPurifyCopy trees K hlen)).card := by
  apply goodPurificationCopies_card_ge K (numberedPurifyCopy trees K hlen)
  intro i
  exact (trees i).badCopies_card_le_one (ht i) (hlen i)

/-- DFHM's `K - NM` bound for the concrete `N × M` array of input wires. -/
theorem goodPurificationCopies_card_ge_NM (N M K : ℕ)
    (copy : Fin N × Fin M → Fin K → PureValue)
    (hwire : ∀ i : Fin N × Fin M,
      (Finset.univ.filter (fun k : Fin K => ¬ (copy i k).IsPure)).card ≤ 1) :
    K - N * M ≤ (goodPurificationCopies K copy).card := by
  simpa using goodPurificationCopies_card_ge K copy hwire

end FairDivision.FE.Hardness
