import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Rank.ENat

open scoped BigOperators
open Set Matroid

namespace FairDivision.BF.Addendum.IdenticalItemsMatroidUnion

variable {Item Agent : Type*}

/-- The natural rank of a finite set, even when the matroid ground is infinite. -/
noncomputable def subsetRank (matroid : Matroid Item) (items : Finset Item) : ℕ :=
  (matroid.eRk (items : Set Item)).toNat

private theorem cast_subsetRank (matroid : Matroid Item) (items : Finset Item) :
    (subsetRank matroid items : ℕ∞) = matroid.eRk (items : Set Item) :=
  ENat.natCast_toNat_eq_self.mpr
    (Matroid.eRk_ne_top_iff.mpr (matroid.isRkFinite_of_finite items.finite_toSet))

private theorem card_le_subsetRank {matroid : Matroid Item} {part items : Finset Item}
    (hindep : matroid.Indep (part : Set Item)) (hsub : part ⊆ items) :
    part.card ≤ subsetRank matroid items := by
  have hle := hindep.encard_le_eRk_of_subset (Finset.coe_subset.mpr hsub)
  rw [Set.encard_coe_eq_coe_finsetCard, ← cast_subsetRank] at hle
  exact_mod_cast hle

private theorem isBasis'_of_card_eq {matroid : Matroid Item} {part items : Finset Item}
    (hindep : matroid.Indep (part : Set Item)) (hsub : part ⊆ items)
    (hcard : part.card = subsetRank matroid items) :
    matroid.IsBasis' (part : Set Item) (items : Set Item) := by
  apply hindep.isBasis'_of_eRk_ge part.finite_toSet (Finset.coe_subset.mpr hsub)
  rw [hindep.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hcard, cast_subsetRank]

variable [DecidableEq Item]

/-- Contraction accounts for exactly the rank already present in the contracted set. -/
theorem subsetRank_contract_add (matroid : Matroid Item) (core rest : Finset Item)
    (hdisj : Disjoint (core : Set Item) (rest : Set Item)) :
    subsetRank (matroid ／ (core : Set Item)) rest + subsetRank matroid core =
      subsetRank matroid (core ∪ rest) := by
  obtain ⟨basis, hbasis⟩ := matroid.exists_isBasis' (core : Set Item)
  obtain ⟨extension, hext, hsub⟩ := hbasis.indep.subset_isBasis'_of_subset
    (hbasis.subset.trans (subset_union_left (t := (rest : Set Item))))
  have hinter : basis = extension ∩ (core : Set Item) :=
    hbasis.eq_of_subset_indep (hext.indep.subset inter_subset_left)
      (subset_inter hsub hbasis.subset) inter_subset_right
  have hdiff : extension \ (core : Set Item) = extension \ basis := by
    rw [hinter]
    tauto_set
  have hindep : matroid.Indep (extension \ (core : Set Item) ∪ basis) :=
    hext.indep.subset (union_subset sdiff_subset hsub)
  have hrest := hext.contract_isBasis' hbasis hindep
  have hset : ((core : Set Item) ∪ (rest : Set Item)) \ (core : Set Item) = rest := by
    have hrest' := hdisj.symm.sdiff_eq_left
    tauto_set
  rw [hset, hdiff] at hrest
  have heq : (matroid ／ (core : Set Item)).eRk (rest : Set Item) +
      matroid.eRk (core : Set Item) = matroid.eRk ((core ∪ rest : Finset Item) : Set Item) := by
    rw [Finset.coe_union, ← hrest.encard_eq_eRk, ← hbasis.encard_eq_eRk,
      ← hext.encard_eq_eRk, encard_sdiff_add_encard_of_subset hsub]
  rw [← cast_subsetRank, ← cast_subsetRank, ← cast_subsetRank] at heq
  exact_mod_cast heq

variable [Fintype Agent]

/-- The indexed parts are disjoint independent sets with union exactly `items`. -/
structure IndependentPartition (matroid : Agent → Matroid Item) (items : Finset Item)
    (part : Agent → Finset Item) : Prop where
  indep : ∀ agent, (matroid agent).Indep (part agent : Set Item)
  disjoint : ((Finset.univ : Finset Agent) : Set Agent).PairwiseDisjoint part
  cover : Finset.univ.biUnion part = items

private theorem IndependentPartition.subset {matroid : Agent → Matroid Item}
    {items : Finset Item} {part : Agent → Finset Item}
    (partition : IndependentPartition matroid items part) (agent : Agent) : part agent ⊆ items := by
  rw [← partition.cover]
  exact fun _ hmem => Finset.mem_biUnion.mpr ⟨agent, Finset.mem_univ _, hmem⟩

theorem IndependentPartition.card_le_sum_subsetRank {matroid : Agent → Matroid Item}
    {items : Finset Item} {part : Agent → Finset Item}
    (partition : IndependentPartition matroid items part) {test : Finset Item}
    (hsub : test ⊆ items) : test.card ≤ ∑ agent, subsetRank (matroid agent) test := by
  have hcover : Finset.univ.biUnion (fun agent => part agent ∩ test) = test := by
    ext item
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, htest⟩
      exact htest
    · intro htest
      have hmem := hsub htest
      rw [← partition.cover] at hmem
      obtain ⟨agent, _, hpart⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨agent, hpart, htest⟩
  calc
    test.card = (Finset.univ.biUnion (fun agent => part agent ∩ test)).card := congrArg _ hcover.symm
    _ ≤ ∑ agent, (part agent ∩ test).card := Finset.card_biUnion_le
    _ ≤ ∑ agent, subsetRank (matroid agent) test := by
      apply Finset.sum_le_sum
      intro agent _
      apply card_le_subsetRank _ Finset.inter_subset_right
      rw [Finset.coe_inter]
      exact (partition.indep agent).inter_right (test : Set Item)

private theorem IndependentPartition.join {matroid coreMatroid restMatroid : Agent → Matroid Item}
    {core rest : Finset Item} {first second : Agent → Finset Item}
    (left : IndependentPartition coreMatroid core first)
    (right : IndependentPartition restMatroid rest second) (hdisj : Disjoint core rest)
    (hindep : ∀ agent, (matroid agent).Indep ((first agent ∪ second agent : Finset Item) : Set Item)) :
    IndependentPartition matroid (core ∪ rest) (fun agent => first agent ∪ second agent) := by
  refine ⟨hindep, ?_, ?_⟩
  · intro agent ha other hb hne
    have cross (agent other : Agent) : Disjoint (first agent) (second other) :=
      Finset.disjoint_of_subset_left (left.subset agent)
        (Finset.disjoint_of_subset_right (right.subset other) hdisj)
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨left.disjoint ha hb hne, (cross other agent).symm⟩,
      cross agent other, right.disjoint ha hb hne⟩
  · rw [← left.cover, ← right.cover]
    ext item
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, exists_or]

omit [DecidableEq Item] in
private theorem subsetRank_mono (matroid : Matroid Item) {first second : Finset Item}
    (hsub : first ⊆ second) : subsetRank matroid first ≤ subsetRank matroid second := by
  have hle := matroid.eRk_mono (Finset.coe_subset.mpr hsub)
  rw [← cast_subsetRank, ← cast_subsetRank] at hle
  exact_mod_cast hle

/-- The sufficiency direction of the finite Edmonds matroid union criterion. -/
theorem exists_independentPartition_of_rank_cover (matroid : Agent → Matroid Item)
    (items : Finset Item) (hcard : ∀ test ⊆ items,
      test.card ≤ ∑ agent, subsetRank (matroid agent) test) :
    ∃ part, IndependentPartition matroid items part := by
  classical
  induction items using Finset.strongInductionOn generalizing matroid with
  | _ items ih =>
    by_cases hempty : items = ∅
    · subst items
      refine ⟨fun _ => ∅, ⟨by simp, by simp [Set.PairwiseDisjoint, Set.Pairwise], ?_⟩⟩
      ext item
      simp [Finset.mem_biUnion]
    by_cases htight : ∃ core : Finset Item, core ⊂ items ∧ core.Nonempty ∧
        core.card = ∑ agent, subsetRank (matroid agent) core
    · obtain ⟨core, hcore, hne, htight⟩ := htight
      obtain ⟨first, hfirst⟩ := ih core hcore matroid
        (fun test htest => hcard test (htest.trans hcore.subset))
      have hle (agent : Agent) : (first agent).card ≤ subsetRank (matroid agent) core :=
        card_le_subsetRank (hfirst.indep agent) (hfirst.subset agent)
      have hsum : (∑ agent, (first agent).card) = ∑ agent, subsetRank (matroid agent) core := by
        rw [← Finset.card_biUnion hfirst.disjoint, hfirst.cover, htight]
      have hbasis (agent : Agent) : (matroid agent).IsBasis' (first agent : Set Item) core := by
        apply isBasis'_of_card_eq (hfirst.indep agent) (hfirst.subset agent)
        by_contra hneRank
        have hlt := Finset.sum_lt_sum (fun other _ => hle other)
          ⟨agent, Finset.mem_univ _, lt_of_le_of_ne (hle agent) hneRank⟩
        exact hlt.ne hsum
      let rest := items \ core
      let contracted (agent : Agent) := matroid agent ／ (core : Set Item)
      have hdisj : Disjoint core rest := Finset.disjoint_left.mpr
        (fun _ hmem hrest => (Finset.mem_sdiff.mp hrest).2 hmem)
      have hrestRank (test : Finset Item) (htest : test ⊆ rest) :
          test.card ≤ ∑ agent, subsetRank (contracted agent) test := by
        have hdt := Finset.disjoint_of_subset_right htest hdisj
        have hsumRank : (∑ agent, (subsetRank (contracted agent) test +
            subsetRank (matroid agent) core)) = ∑ agent, subsetRank (matroid agent) (core ∪ test) :=
          Finset.sum_congr rfl (fun agent _ => subsetRank_contract_add (matroid agent) core test
            (Finset.disjoint_coe.mpr hdt))
        rw [Finset.sum_add_distrib] at hsumRank
        have hcov := hcard (core ∪ test)
          (Finset.union_subset hcore.subset (htest.trans Finset.sdiff_subset))
        rw [Finset.card_union_of_disjoint hdt, ← hsumRank, ← htight] at hcov
        omega
      obtain ⟨second, hsecond⟩ := ih rest (Finset.sdiff_ssubset hcore.subset hne) contracted
        hrestRank
      have hjoin := hfirst.join hsecond hdisj (matroid := matroid) (fun agent => by
        rw [Finset.coe_union, Set.union_comm]
        exact ((hbasis agent).contract_indep_iff.mp (hsecond.indep agent)).1)
      exact ⟨_, Finset.union_sdiff_of_subset hcore.subset ▸ hjoin⟩
    · obtain ⟨item, hitem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hsingle : ({item} : Finset Item) ⊆ items := Finset.singleton_subset_iff.mpr hitem
      have hpos : 0 < ∑ agent, subsetRank (matroid agent) {item} := by
        exact Nat.succ_le_iff.mp (by simpa using hcard {item} hsingle)
      obtain ⟨chosen, _, hchosen⟩ := Finset.sum_pos_iff.mp hpos
      have hrank : subsetRank (matroid chosen) ({item} : Finset Item) = 1 := by
        have hle := (matroid chosen).eRk_singleton_le item
        rw [← Finset.coe_singleton, ← cast_subsetRank] at hle
        have hleNat : subsetRank (matroid chosen) ({item} : Finset Item) ≤ 1 := by
          exact_mod_cast hle
        omega
      have hindep : (matroid chosen).Indep ({item} : Set Item) := by
        apply Matroid.indep_singleton.mpr (Matroid.eRk_singleton_eq_one_iff.mp ?_)
        rw [← Finset.coe_singleton, ← cast_subsetRank, hrank]
        rfl
      let cut (agent : Agent) : Finset Item := if agent = chosen then {item} else ∅
      have hcut (agent : Agent) : cut agent ⊆ {item} := by
        by_cases heq : agent = chosen <;> simp [cut, heq]
      let rest := items \ {item}
      let contracted (agent : Agent) := matroid agent ／ (cut agent : Set Item)
      have hdisj : Disjoint ({item} : Finset Item) rest := Finset.disjoint_left.mpr
        (fun _ hmem hrest => (Finset.mem_sdiff.mp hrest).2 hmem)
      have hcost : (∑ agent, subsetRank (matroid agent) (cut agent)) = 1 := by
        rw [Finset.sum_eq_single chosen]
        · simpa [cut] using hrank
        · intro other _ hne
          simp [cut, hne, subsetRank]
        · simp
      have hrest : rest ⊂ items := Finset.sdiff_ssubset hsingle (by simp)
      have hrestRank (test : Finset Item) (htest : test ⊆ rest) :
          test.card ≤ ∑ agent, subsetRank (contracted agent) test := by
        by_cases hn : test.Nonempty
        · have hp : test ⊂ items := lt_of_le_of_lt htest hrest
          have hlt := lt_of_le_of_ne (hcard test hp.subset)
            (fun heq => htight ⟨test, hp, hn, heq⟩)
          have hpoint (agent : Agent) : subsetRank (matroid agent) test ≤
              subsetRank (contracted agent) test + subsetRank (matroid agent) (cut agent) := by
            rw [subsetRank_contract_add _ _ _ (Finset.disjoint_coe.mpr
              (Finset.disjoint_of_subset_left (hcut agent)
                (Finset.disjoint_of_subset_right htest hdisj)))]
            exact subsetRank_mono _ Finset.subset_union_right
          have hsumRank := Finset.sum_le_sum (s := (Finset.univ : Finset Agent))
            (fun agent _ => hpoint agent)
          rw [Finset.sum_add_distrib, hcost] at hsumRank
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
          exact Nat.zero_le _
      obtain ⟨second, hsecond⟩ := ih rest hrest contracted hrestRank
      have hfirst : IndependentPartition matroid {item} cut := by
        refine ⟨?_, ?_, ?_⟩
        · intro agent
          by_cases heq : agent = chosen
          · subst agent
            simpa [cut] using hindep
          · simp [cut, heq]
        · intro agent _ other _ hne
          change Disjoint (cut agent) (cut other)
          by_cases heq : agent = chosen
          · have hother : other ≠ chosen := fun h => hne (heq.trans h.symm)
            simp [cut, hother]
          · simp [cut, heq]
        · ext member
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨agent, hmem⟩
            exact hcut agent hmem
          · exact fun hmem => ⟨chosen, by simpa [cut] using hmem⟩
      have hjoin := hfirst.join hsecond hdisj (matroid := matroid) (fun agent => by
        rw [Finset.coe_union, Set.union_comm]
        exact ((hfirst.indep agent).isBasis_self.isBasis'.contract_indep_iff.mp
          (hsecond.indep agent)).1)
      exact ⟨_, Finset.union_sdiff_of_subset hsingle ▸ hjoin⟩

/-- On a finite set, a family of matroids can partition the set into independent
parts if and only if its ranks cover the cardinality of every subset. -/
theorem exists_independentPartition_iff_rank_cover (matroid : Agent → Matroid Item)
    (items : Finset Item) : (∃ part, IndependentPartition matroid items part) ↔
      ∀ test ⊆ items, test.card ≤ ∑ agent, subsetRank (matroid agent) test :=
  ⟨fun ⟨_, partition⟩ _ => partition.card_le_sum_subsetRank,
    exists_independentPartition_of_rank_cover matroid items⟩


end FairDivision.BF.Addendum.IdenticalItemsMatroidUnion
