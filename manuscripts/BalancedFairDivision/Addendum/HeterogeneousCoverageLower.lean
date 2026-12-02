import BalancedFairDivision.Addendum.Definitions

/-! Deterministic coverage lower bound for heterogeneous value queries. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.HeterogeneousCoverage

abbrev Valuation (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev Query (n m : ℕ) := Fin n × Finset (Fin m)

inductive ValueProgram (n m : ℕ) (α : Type) where
  | done (output : α)
  | ask (agent : Fin n) (items : Finset (Fin m)) (next : ℝ → ValueProgram n m α)

namespace ValueProgram

noncomputable def run {n m : ℕ} {α : Type} (v : Valuation n m) :
    ValueProgram n m α → α × List (Query n m)
  | .done output => (output, [])
  | .ask agent items next =>
      let result := run v (next (v agent items))
      (result.1, (agent, items) :: result.2)

theorem run_eq_of_agree {n m : ℕ} {α : Type} (p : ValueProgram n m α)
    (v w : Valuation n m)
    (agree : ∀ query ∈ (p.run v).2, w query.1 query.2 = v query.1 query.2) :
    p.run w = p.run v := by
  induction p with
  | done output => rfl
  | ask agent items next ih =>
    simp only [run] at agree ⊢
    rw [agree (agent, items) (by simp)]
    rw [ih (v agent items) (fun query hquery => agree query (by simp [hquery]))]

end ValueProgram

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

def NormalizedMonotone {n m : ℕ} (v : Valuation n m) : Prop :=
  ∀ agent, v agent ∅ = 0 ∧ Monotone (v agent)

noncomputable def thresholdOracle {n m : ℕ} (q : ℕ) (marks : Fin n → Finset (Fin m)) :
    Valuation n m := by
  classical
  exact fun agent items => if q < items.card ∨ ¬ Disjoint items (marks agent) then 1 else 0

noncomputable def baseline {n m : ℕ} (q : ℕ) : Valuation n m :=
  thresholdOracle q fun _ => ∅

theorem thresholdOracle_normalizedMonotone {n m : ℕ} (q : ℕ)
    (marks : Fin n → Finset (Fin m)) : NormalizedMonotone (thresholdOracle q marks) := by
  classical
  intro agent
  refine ⟨by simp [thresholdOracle], ?_⟩
  intro small large hsub
  have himp : (q < small.card ∨ ¬ Disjoint small (marks agent)) →
      (q < large.card ∨ ¬ Disjoint large (marks agent)) := by
    rintro (hcard | hmark)
    · exact Or.inl (hcard.trans_le (Finset.card_le_card hsub))
    · exact Or.inr fun hdis => hmark (Finset.disjoint_of_subset_left hsub hdis)
  simp only [thresholdOracle]
  split_ifs with hsmall hlarge hlarge <;> first | exact (hlarge (himp hsmall)).elim | norm_num

private theorem balanced_card {n q : ℕ} (hn : 0 < n)
    {A : Allocation n (n * q)} (h : IsBalanced A) (agent : Fin n) :
    (bundle A agent).card = q := by
  simpa [upperSize, Nat.mul_div_cancel_left q hn] using h agent

theorem heterogeneous_coverage_lower {n q k : ℕ} (hn : 2 ≤ n) (_hk : 1 ≤ k) (_hkq : k < q)
    (program : ValueProgram n (n * q) (Allocation n (n * q)))
    (correct : ∀ v, NormalizedMonotone v →
      IsBalanced (program.run v).1 ∧ IsEFkk k v (program.run v).1) :
    n * (n - 1) * (q - k) ≤ q * (program.run (baseline q)).2.length := by
  classical
  let result := program.run (baseline q)
  let coverage := covered q result.2
  have hcard := balanced_card (by omega : 0 < n)
    (correct (baseline q) (thresholdOracle_normalizedMonotone q fun _ => ∅)).1
  apply le_trans _ (card_covered_le q result.2)
  apply card_coverage_of_pairwise result.1 coverage
  intro observer owner different
  by_contra! few
  let marks := bundle result.1 owner \ seen coverage observer
  have marksLarge : k < marks.card := by
    dsimp [marks]
    rw [Finset.card_sdiff, hcard owner, Finset.inter_comm]
    omega
  let marked (agent : Fin n) := if agent = observer then marks else ∅
  let adversary := thresholdOracle q marked
  have sameRun : program.run adversary = result := by
    apply ValueProgram.run_eq_of_agree
    rintro ⟨agent, items⟩ hquery
    by_cases hsize : q < items.card
    · simp [adversary, baseline, thresholdOracle, hsize]
    · by_cases same : agent = observer
      · subst agent
        have misses : Disjoint items marks := by
          refine Finset.disjoint_left.mpr ?_
          intro item hitem hmark
          exact (Finset.mem_sdiff.mp hmark).2 (mem_seen.mpr
            (mem_covered.mpr ⟨items, hquery, Nat.le_of_not_gt hsize, hitem⟩))
        simp [adversary, baseline, thresholdOracle, hsize, marked, misses]
      · simp [adversary, baseline, thresholdOracle, hsize, marked, same]
  have fair := (correct adversary (thresholdOracle_normalizedMonotone q marked)).2
  rw [sameRun] at fair
  obtain ⟨ownDeletion, otherDeletion, _, otherBudget, comparison⟩ := fair observer owner
  have ownMisses : Disjoint (bundle result.1 observer \ ownDeletion) marks := by
    refine Finset.disjoint_left.mpr ?_
    intro item hown hmark
    exact different ((bundle_owner (Finset.mem_sdiff.mp hown).1).symm.trans
      (bundle_owner (Finset.mem_sdiff.mp hmark).1))
  have ownSmall : ¬ q < (bundle result.1 observer \ ownDeletion).card := by
    apply Nat.not_lt.mpr
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hcard observer).le
  have otherHits : ¬ Disjoint (bundle result.1 owner \ otherDeletion) marks := by
    intro hdis
    have hsub : marks ⊆ otherDeletion := by
      intro item hmark
      by_contra hnot
      exact Finset.disjoint_left.mp hdis
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmark).1, hnot⟩) hmark
    exact (marksLarge.not_ge ((Finset.card_le_card hsub).trans otherBudget.2))
  norm_num [adversary, thresholdOracle, marked, otherHits, ownMisses, ownSmall] at comparison

end FairDivision.BF.Addendum.HeterogeneousCoverage
