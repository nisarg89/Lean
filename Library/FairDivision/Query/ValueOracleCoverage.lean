import FairDivision.Query.ValueProgram

/-! Counting the item entries covered by a transcript of subset queries. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Query.ValueOracle

def covered {n m : ℕ} (q : ℕ) : List (Query n m) → Finset (Fin n × Fin m)
  | [] => ∅
  | (agent, items) :: rest =>
      if items.card ≤ q then ({agent} : Finset (Fin n)) ×ˢ items ∪ covered q rest
      else covered q rest

theorem mem_covered {n m q : ℕ} {queries : List (Query n m)}
    {agent : Fin n} {item : Fin m} :
    (agent, item) ∈ covered q queries ↔
      ∃ items, (agent, items) ∈ queries ∧ items.card ≤ q ∧ item ∈ items := by
  induction queries with
  | nil => simp [covered]
  | cons query rest ih =>
    obtain ⟨other, queried⟩ := query
    by_cases h : queried.card ≤ q
    · simp only [covered, ite_eq_left h, Finset.mem_union, Finset.mem_product,
        Finset.mem_singleton, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hm⟩ | ⟨items, hmem, hcard, hm⟩)
        · exact ⟨queried, Or.inl ⟨rfl, rfl⟩, h, hm⟩
        · exact ⟨items, Or.inr hmem, hcard, hm⟩
      · rintro ⟨items, ⟨heq, rfl⟩ | hmem, hcard, hm⟩
        · exact Or.inl ⟨heq, hm⟩
        · exact Or.inr ⟨items, hmem, hcard, hm⟩
    · simp only [covered, ite_eq_right h, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨items, hmem, hcard, hm⟩
        exact ⟨items, Or.inr hmem, hcard, hm⟩
      · rintro ⟨items, ⟨_, rfl⟩ | hmem, hcard, hm⟩
        · exact (h hcard).elim
        · exact ⟨items, hmem, hcard, hm⟩

theorem card_covered_le {n m : ℕ} (q : ℕ) (queries : List (Query n m)) :
    (covered q queries).card ≤ q * queries.length := by
  induction queries with
  | nil => simp [covered]
  | cons query rest ih =>
    obtain ⟨agent, items⟩ := query
    by_cases h : items.card ≤ q
    · simp only [covered, ite_eq_left h, List.length_cons, Nat.mul_succ]
      refine (Finset.card_union_le _ _).trans ?_
      simpa only [Finset.card_product, Finset.card_singleton, one_mul, add_comm]
        using Nat.add_le_add h ih
    · simpa only [covered, ite_eq_right h, List.length_cons, Nat.mul_succ] using
        ih.trans (Nat.le_add_right (q * rest.length) q)

def seen {n m : ℕ} (coverage : Finset (Fin n × Fin m)) (observer : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun item => (observer, item) ∈ coverage

private theorem mem_seen {n m : ℕ} {coverage : Finset (Fin n × Fin m)}
    {observer : Fin n} {item : Fin m} : item ∈ seen coverage observer ↔
      (observer, item) ∈ coverage := by simp [seen]

private theorem bundle_owner {n m : ℕ} {A : Allocation n m} {owner : Fin n}
    {item : Fin m} (h : item ∈ bundle A owner) : A item = owner := by
  simpa [bundle] using h

theorem card_coverage_of_pairwise {n m required : ℕ} (A : Allocation n m)
    (coverage : Finset (Fin n × Fin m))
    (hits : ∀ observer owner, observer ≠ owner →
      required ≤ (bundle A owner ∩ seen coverage observer).card) :
    n * (n - 1) * required ≤ coverage.card := by
  let others (observer : Fin n) := Finset.univ.erase observer
  let block (observer owner : Fin n) := bundle A owner ∩ seen coverage observer
  have fiberBound (observer : Fin n) : (n - 1) * required ≤ (seen coverage observer).card := by
    have disjointBlocks : (↑(others observer) : Set (Fin n)).PairwiseDisjoint (block observer) := by
      intro first _ second _ different
      refine Finset.disjoint_left.mpr ?_
      intro item firstMem secondMem
      exact different ((bundle_owner (Finset.mem_inter.mp firstMem).1).symm.trans
        (bundle_owner (Finset.mem_inter.mp secondMem).1))
    have subsetFiber : (others observer).biUnion (block observer) ⊆ seen coverage observer := by
      intro item hitem
      obtain ⟨owner, _, hmem⟩ := Finset.mem_biUnion.mp hitem
      exact (Finset.mem_inter.mp hmem).2
    calc
      _ = ∑ _owner ∈ others observer, required := by simp [others]
      _ ≤ ∑ owner ∈ others observer, (block observer owner).card :=
        Finset.sum_le_sum fun owner howner =>
          hits observer owner (Finset.mem_erase.mp howner).1.symm
      _ = ((others observer).biUnion (block observer)).card :=
        (Finset.card_biUnion disjointBlocks).symm
      _ ≤ _ := Finset.card_le_card subsetFiber
  let row (observer : Fin n) := ({observer} : Finset (Fin n)) ×ˢ seen coverage observer
  have disjointRows : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint row := by
    intro first _ second _ different
    refine Finset.disjoint_left.mpr ?_
    intro pair firstMem secondMem
    have firstEq := Finset.mem_singleton.mp (Finset.mem_product.mp firstMem).1
    have secondEq := Finset.mem_singleton.mp (Finset.mem_product.mp secondMem).1
    exact different (firstEq.symm.trans secondEq)
  have subsetCoverage : Finset.univ.biUnion row ⊆ coverage := by
    rintro ⟨agent, item⟩ hmem
    obtain ⟨observer, _, hrow⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨hagent, hitem⟩ := Finset.mem_product.mp hrow
    have same : agent = observer := Finset.mem_singleton.mp hagent
    exact same.symm ▸ mem_seen.mp hitem
  calc
    _ = ∑ _observer : Fin n, (n - 1) * required := by simp [Nat.mul_assoc]
    _ ≤ ∑ observer : Fin n, (row observer).card :=
      Finset.sum_le_sum fun observer _ => by simpa [row] using fiberBound observer
    _ = (Finset.univ.biUnion row).card := (Finset.card_biUnion disjointRows).symm
    _ ≤ _ := Finset.card_le_card subsetCoverage

end FairDivision.Query.ValueOracle
