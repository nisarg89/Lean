import FairDivision.Query.ValueProgram
import Mathlib.Combinatorics.Pigeonhole

/-! Consistent membership-query adversaries by refinement of candidate sets. -/

open scoped BigOperators

namespace FairDivision.Query.MembershipHalving

theorem card_le_twice_larger {Item : Type*} [DecidableEq Item]
    (candidates query : Finset Item) :
    candidates.card ≤ 2 * max (candidates ∩ query).card (candidates \ query).card := by
  have partition := Finset.card_sdiff_add_card_inter candidates query
  omega

noncomputable def markedValue {m : ℕ} (marks query : Finset (Fin m)) : ℝ :=
  if (marks ∩ query).Nonempty then 1 else 0

private noncomputable def step {m k cutoff : ℕ} (pool query : Finset (Fin m))
    (enough : k + 1 ≤ pool.card) : ℝ × Finset (Fin m) := by
  classical
  exact if pool.card ≤ cutoff then
    let marks := (Finset.exists_subset_card_eq enough).choose
    (markedValue marks query, marks)
  else if (pool \ query).card ≤ (pool ∩ query).card then (1, pool ∩ query)
  else (0, pool \ query)

private theorem step_spec {m k cutoff : ℕ} (hcut : 2 * k ≤ cutoff)
    (pool query : Finset (Fin m)) (enough : k + 1 ≤ pool.card) :
    let out := step (cutoff := cutoff) pool query enough
    out.2 ⊆ pool ∧ k + 1 ≤ out.2.card ∧
      pool.card ≤ 2 * max cutoff out.2.card ∧
      ∀ marks ⊆ out.2, marks.card = k + 1 → markedValue marks query = out.1 := by
  classical
  dsimp only [step]
  split
  · rename_i small
    dsimp only []
    obtain ⟨sub, size⟩ := (Finset.exists_subset_card_eq enough).choose_spec
    refine ⟨sub, by omega, by omega, ?_⟩
    intro marks hmarks hsize
    have eq := Finset.eq_of_subset_of_card_le hmarks (by omega)
    rw [eq]
  · rename_i large
    have half := card_le_twice_larger pool query
    split
    · rename_i larger
      dsimp only []
      rw [max_eq_left larger] at half
      refine ⟨Finset.inter_subset_left, by omega, by omega, ?_⟩
      intro marks sub size
      obtain ⟨item, hit⟩ := Finset.card_pos.mp (by omega : 0 < marks.card)
      exact ite_eq_left ⟨item, Finset.mem_inter.mpr ⟨hit, (Finset.mem_inter.mp (sub hit)).2⟩⟩
    · rename_i larger
      dsimp only []
      rw [max_eq_right (by omega)] at half
      refine ⟨Finset.sdiff_subset, by omega, by omega, ?_⟩
      intro marks sub _
      exact ite_eq_right (fun ⟨item, hit⟩ =>
        (Finset.mem_sdiff.mp (sub (Finset.mem_inter.mp hit).1)).2 (Finset.mem_inter.mp hit).2)

/-- Unlike the two-agent window program, this decision tree permits arbitrary subset queries. -/
inductive QueryProgram (n m : ℕ) (Output : Type) where
  | done (output : Output)
  | ask (agent : Fin n) (query : Finset (Fin m)) (next : ℝ → QueryProgram n m Output)

def QueryProgram.run {n m : ℕ} {Output : Type} (v : Fin n → Finset (Fin m) → ℝ) :
    QueryProgram n m Output → Output × List (Fin n)
  | .done output => (output, [])
  | .ask agent query next =>
    let result := (next (v agent query)).run v
    (result.1, agent :: result.2)

noncomputable def profile {Pair : Type*} {n m : ℕ} (owner : Fin n → Option Pair)
    (marks : Pair → Finset (Fin m)) (agent : Fin n) (query : Finset (Fin m)) : ℝ :=
  (owner agent).elim 0 (fun pair => markedValue (marks pair) query)

def hits {Pair : Type*} [DecidableEq Pair] {n : ℕ} (owner : Fin n → Option Pair)
    (pair : Pair) (trace : List (Fin n)) : ℕ :=
  trace.countP (fun agent => decide (owner agent = some pair))

theorem exists_consistent_run {Pair : Type*} [DecidableEq Pair] {n m k cutoff : ℕ}
    {Output : Type} (owner : Fin n → Option Pair) (program : QueryProgram n m Output)
    (hcut : 2 * k ≤ cutoff) (pool : Pair → Finset (Fin m))
    (enough : ∀ pair, k + 1 ≤ (pool pair).card) :
    ∃ (final : Pair → Finset (Fin m)) (output : Output) (trace : List (Fin n)),
      (∀ pair, final pair ⊆ pool pair ∧ k + 1 ≤ (final pair).card ∧
        (pool pair).card ≤ 2 ^ hits owner pair trace * max cutoff (final pair).card) ∧
      ∀ marks : Pair → Finset (Fin m), (∀ pair, marks pair ⊆ final pair ∧
        (marks pair).card = k + 1) → program.run (profile owner marks) = (output, trace) := by
  classical
  induction program generalizing pool with
  | done output =>
    exact ⟨pool, output, [], fun pair => ⟨Finset.Subset.refl _, enough pair,
      by simp [hits]⟩, fun _ _ => rfl⟩
  | ask agent query next ih =>
    cases howner : owner agent with
    | none =>
      obtain ⟨final, output, trace, inv, consistent⟩ := ih 0 pool enough
      refine ⟨final, output, agent :: trace, fun pair => ?_, fun marks hmarks => ?_⟩
      · simpa [hits, howner] using inv pair
      · simp [QueryProgram.run, profile, howner, consistent marks hmarks]
    | some pair =>
      let out := step (cutoff := cutoff) (pool pair) query (enough pair)
      obtain ⟨sub, size, half, answer⟩ := step_spec hcut (pool pair) query (enough pair)
      let updated := Function.update pool pair out.2
      have hupdated : ∀ other, k + 1 ≤ (updated other).card := by
        intro other
        by_cases eq : other = pair
        · subst other; simpa [updated] using size
        · simpa [updated, eq] using enough other
      obtain ⟨final, output, trace, inv, consistent⟩ := ih out.1 updated hupdated
      refine ⟨final, output, agent :: trace, ?_, ?_⟩
      · intro other
        obtain ⟨contained, enoughFinal, bound⟩ := inv other
        by_cases eq : other = pair
        · subst other
          have contained' : final pair ⊆ out.2 := by simpa [updated] using contained
          have bound' : out.2.card ≤ 2 ^ hits owner pair trace * max cutoff (final pair).card := by
            simpa [updated] using bound
          refine ⟨contained'.trans sub, enoughFinal, ?_⟩
          rw [show hits owner pair (agent :: trace) = hits owner pair trace + 1 by
            simp [hits, howner], pow_succ]
          have hmax : max cutoff out.2.card ≤
              2 ^ hits owner pair trace * max cutoff (final pair).card := by
            refine max_le ((le_max_left cutoff (final pair).card).trans ?_) bound'
            exact Nat.le_mul_of_pos_left _ (by positivity)
          exact half.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using
            Nat.mul_le_mul_left 2 hmax)
        · have ne : pair ≠ other := Ne.symm eq
          simpa [updated, eq, hits, howner, ne] using inv other
      · intro marks hmarks
        have hsub : marks pair ⊆ out.2 := (hmarks pair).1.trans (by
          simpa [updated] using (inv pair).1)
        have response : (profile owner marks) agent query = out.1 := by
          simpa [profile, howner] using answer (marks pair) hsub (hmarks pair).2
        simp [QueryProgram.run, response, consistent marks hmarks]

theorem sum_hits_le_length {Pair : Type*} [Fintype Pair] [DecidableEq Pair] {n : ℕ}
    (owner : Fin n → Option Pair) (trace : List (Fin n)) :
    (∑ pair : Pair, hits owner pair trace) ≤ trace.length := by
  induction trace with
  | nil => simp [hits]
  | cons agent trace ih =>
    have count (pair : Pair) : hits owner pair (agent :: trace) =
        hits owner pair trace + (if owner agent = some pair then 1 else 0) := by
      simp [hits, List.countP_cons]
    have one : (∑ pair : Pair, if owner agent = some pair then 1 else 0) ≤ (1 : ℕ) := by
      cases owner agent with
      | none => simp
      | some pair =>
        rw [Finset.sum_eq_single pair]
        · simp
        · intro other _ ne
          simp [Ne.symm ne]
        · simp
    simp only [count, Finset.sum_add_distrib, List.length_cons]
    exact Nat.add_le_add ih one

/-- One shared-OR profile forces the ceiling of `log₂(q/k)` queries to every pair. -/
end FairDivision.Query.MembershipHalving
