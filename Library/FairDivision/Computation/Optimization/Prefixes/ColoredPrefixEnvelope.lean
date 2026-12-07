import FairDivision.Computation.Optimization.Convexity.OrderedPrefixBest
import FairDivision.Finite.ExactFairness.ConsecutiveColorPrefix

import Mathlib.Data.Finset.Card
/-!
# Prefix improvement from coloring consecutive sorted pairs

If a descending nonnegative list is paired consecutively and each
pair is split between two colors, then the two color prefix maxima
of length `k` jointly attain the original combined prefix maximum of
length `2k`.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Splitting adjacent sorted pairs gives combined colored prefixes
at least as large as the unrestricted `2k` prefix. -/
theorem colored_prefixes_ge_combined
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (l : List α) (hl : l.Nodup)
    (horder : l.Pairwise (fun x y => u x ≥ u y))
    (hnonneg : ∀ x ∈ l, 0 ≤ u x)
    (C : Finset α)
    (hpair : ∀ q ∈ (consecutivePairing l).1,
      (q.1 ∈ C) ↔ (q.2 ∉ C))
    (k : ℕ) :
    finitePrefixBest u (l.toFinset.filter (· ∈ C)) k +
      finitePrefixBest u (l.toFinset.filter (· ∉ C)) k ≥
        finitePrefixBest u l.toFinset (2 * k) := by
  classical
  let T := (l.take (2 * k)).toFinset
  let TC := T.filter (· ∈ C)
  let TD := T.filter (· ∉ C)
  have hTCcard : TC.card ≤ k := by
    change ((l.take (2 * k)).toFinset.filter (· ∈ C)).card ≤ k
    calc
      _ = (l.take (2 * k)).countP (· ∈ C) :=
        List.Nodup.card_eq_countP (hl.take)
      _ ≤ k := consecutivePairing_prefix_countP_mem_le C l hpair k
  have hTDcard : TD.card ≤ k := by
    change ((l.take (2 * k)).toFinset.filter (· ∉ C)).card ≤ k
    calc
      _ = (l.take (2 * k)).countP (· ∉ C) :=
        List.Nodup.card_eq_countP (hl.take)
      _ ≤ k := consecutivePairing_prefix_countP_not_mem_le C l hpair k
  have hTCsub : TC ⊆ l.toFinset.filter (· ∈ C) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxt : x ∈ l.take (2 * k) := by
      simpa [T] using hx'.1
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_of_mem_take hxt), hx'.2⟩
  have hTDsub : TD ⊆ l.toFinset.filter (· ∉ C) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxt : x ∈ l.take (2 * k) := by
      simpa [T] using hx'.1
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_of_mem_take hxt), hx'.2⟩
  have hTCcandidate : TC ∈ finitePrefixCandidates
      (l.toFinset.filter (· ∈ C)) k :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hTCsub, hTCcard⟩
  have hTDcandidate : TD ∈ finitePrefixCandidates
      (l.toFinset.filter (· ∉ C)) k :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hTDsub, hTDcard⟩
  have hTCle : (∑ x ∈ TC, u x) ≤
      finitePrefixBest u (l.toFinset.filter (· ∈ C)) k := by
    unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    exact ⟨TC, hTCcandidate, le_rfl⟩
  have hTDle : (∑ x ∈ TD, u x) ≤
      finitePrefixBest u (l.toFinset.filter (· ∉ C)) k := by
    unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    exact ⟨TD, hTDcandidate, le_rfl⟩
  have hsplit : (∑ x ∈ TC, u x) + (∑ x ∈ TD, u x) =
      ∑ x ∈ T, u x := by
    simpa [TC, TD] using Finset.sum_filter_add_sum_filter_not
      T (· ∈ C) u
  rw [finitePrefixBest_eq_ordered_list_sum u l hl horder hnonneg (2 * k)]
  linarith

end FairDivision.Optimization
