import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseComparisonAlphabet
import Mathlib.Data.List.Nodup

/-!
# Unique entries in the physical row and column alphabets

The bounded alphabet generators do not repeat a typed row or column.
The key lemma isolates the usual nested-loop argument: each block is
unique and the outer loop index is recoverable from every output.
This lets the numeric rank serializer omit a duplicate-removal program.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A nested list generator has no duplicates when its blocks have no
duplicates and each generated value retains its outer-loop key. -/
theorem sparseFE_nodup_flatMap_of_key
    {α β : Type*} (xs : List α) (f : α → List β)
    (key : β → α)
    (hxs : xs.Nodup)
    (hblocks : ∀ a, (f a).Nodup)
    (hkey : ∀ a, ∀ b ∈ f a, key b = a) :
    (xs.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨(fun a _ => hblocks a), hxs.imp ?_⟩
  intro a a' hne
  apply List.disjoint_left.mpr
  intro b hb hb'
  exact hne ((hkey a b hb).symm.trans (hkey a' b hb'))

/-- The filtered second-agent list at a fixed first agent is unique. -/
theorem sparseFEAgentPairInner_nodup {n : ℕ} (i : Fin n) :
    ((List.finRange n).filterMap fun j =>
      if h : i < j then some (⟨(i, j), h⟩ :
        {ij : Fin n × Fin n // ij.1 < ij.2}) else none).Nodup := by
  apply (List.nodup_finRange n).filterMap
  intro j j' b hb hb'
  split_ifs at hb hb' <;> simp_all
  exact congrArg (fun ij : {ij : Fin n × Fin n // ij.1 < ij.2} => ij.1.2)
    (hb.trans hb'.symm)

/-- Every ordered agent pair is generated once. -/
theorem sparseFEAgentPairAlphabet_nodup (n : ℕ) :
    (sparseFEAgentPairAlphabet n).Nodup := by
  unfold sparseFEAgentPairAlphabet
  apply sparseFE_nodup_flatMap_of_key
    (List.finRange n)
    (fun i => (List.finRange n).filterMap fun j =>
      if h : i < j then some
        (⟨(i, j), h⟩ :
          {ij : Fin n × Fin n // ij.1 < ij.2})
      else none)
    (fun ij => ij.1.1)
  · exact List.nodup_finRange n
  · intro i
    exact sparseFEAgentPairInner_nodup i
  · intro i b hb
    rcases List.mem_filterMap.mp hb with ⟨j, _, hj⟩
    split_ifs at hj <;> simp_all
    exact (congrArg (fun ij : {ij : Fin n × Fin n // ij.1 < ij.2} => ij.1.1) hj).symm

/-- The item index is recoverable from each row in an item block. -/
theorem sparseFERowAlphabet_nodup (n m : ℕ) :
    (sparseFERowAlphabet n m).Nodup := by
  unfold sparseFERowAlphabet
  apply sparseFE_nodup_flatMap_of_key
    (List.finRange m)
    (fun g => (sparseFEAgentPairAlphabet n).map fun ij => (g, ij))
    (fun r => r.1)
  · exact List.nodup_finRange m
  · intro g
    exact (sparseFEAgentPairAlphabet_nodup n).map
      (fun x y h => by simpa using congrArg Prod.snd h)
  · intro g r hr
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hr
    rfl

/-- The potential-column filter retains the agent index uniquely. -/
theorem sparseFEPotentialColumnAlphabet_nodup
    {n : ℕ} (anchor : Fin n) :
    ((List.finRange n).filterMap fun i =>
      if h : i ≠ anchor then
        some (Sum.inr (⟨i, h⟩ : {j : Fin n // j ≠ anchor}) :
          ComparisonEquationColumn n anchor)
      else none).Nodup := by
  apply (List.nodup_finRange n).filterMap
  intro i i' c hc hc'
  split_ifs at hc hc' <;> simp_all
  exact congrArg Subtype.val (Sum.inr.inj (hc.trans hc'.symm))

/-- Weight and unanchored potential columns are disjoint and unique. -/
theorem sparseFEColumnAlphabet_nodup
    {n : ℕ} (anchor : Fin n) :
    (sparseFEColumnAlphabet anchor).Nodup := by
  unfold sparseFEColumnAlphabet
  apply List.Nodup.append
  · exact (List.nodup_finRange n).map Sum.inl_injective
  · exact sparseFEPotentialColumnAlphabet_nodup anchor
  · apply List.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hc'
    split_ifs at hj <;> simp_all

end FairDivision.FE
