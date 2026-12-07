import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoOwnerWords
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Exact count semantics for a physical ordinary FE balance scan

The cheapest uniform machine scans the `m` owner words once per agent,
using one count register. At fixed agent count this is polynomial and
avoids a dynamically indexed count array. The prefix-count recurrence
and final bridge to `IsBalanced` are purely finite-list facts.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Number of the first `k` item-owner words equal to agent `i`. -/
def ordinaryOwnerPrefixCount
    {n m : ℕ} (A : Allocation n m)
    (i : Fin n) (k : ℕ) : ℕ :=
  ((rationalParetoOwnerWords A).take k).count i.val

theorem ordinaryOwnerPrefixCount_zero
    {n m : ℕ} (A : Allocation n m)
    (i : Fin n) :
    ordinaryOwnerPrefixCount A i 0 = 0 := by
  simp [ordinaryOwnerPrefixCount]

theorem ordinaryOwnerPrefixCount_step
    {n m : ℕ} (A : Allocation n m)
    (i : Fin n) (k : ℕ) (hk : k < m) :
    ordinaryOwnerPrefixCount A i (k + 1) =
      ordinaryOwnerPrefixCount A i k +
        if A ⟨k, hk⟩ = i then 1 else 0 := by
  let xs := rationalParetoOwnerWords A
  have hlen : xs.length = m := rationalParetoOwnerWords_length A
  have hkxs : k < xs.length := by simpa [hlen] using hk
  have hentry : xs[k] = (A ⟨k, hk⟩).val := by
    simp [xs, rationalParetoOwnerWords]
  have htake := List.take_concat_get' xs k hkxs
  have hcount :
      (xs.take (k + 1)).count i.val =
        (xs.take k).count i.val +
          if xs[k] = i.val then 1 else 0 := by
    rw [← htake, List.count_append]
    by_cases h : xs[k] = i.val
    · simp [h]
    · simp [h]
  simpa [ordinaryOwnerPrefixCount, xs, hentry,
    Fin.val_inj] using hcount

theorem ordinaryOwnerPrefixCount_le
    {n m : ℕ} (A : Allocation n m)
    (i : Fin n) (k : ℕ) :
    ordinaryOwnerPrefixCount A i k ≤ k := by
  calc
    ordinaryOwnerPrefixCount A i k ≤
        ((rationalParetoOwnerWords A).take k).length :=
      List.count_le_length
    _ ≤ k := List.length_take_le _ _

/-- Counting numeric owner words recovers exactly the finite bundle
cardinality used by the manuscript-facing balanced-allocation definition. -/
theorem ordinaryOwnerPrefixCount_full_eq_bundle_card
    {n m : ℕ} (A : Allocation n m)
    (i : Fin n) :
    ordinaryOwnerPrefixCount A i m =
      (bundle A i).card := by
  let xs : List.Vector ℕ m :=
    List.Vector.ofFn (fun g : Fin m => (A g).val)
  have h := Fin.card_filter_univ_eq_vector_get_eq_count
    i.val xs
  have hxs : xs.toList = rationalParetoOwnerWords A := by
    simp [xs, List.Vector.toList_ofFn,
      rationalParetoOwnerWords]
  rw [hxs] at h
  have hcount :
      ordinaryOwnerPrefixCount A i m =
        (rationalParetoOwnerWords A).count i.val := by
    exact congrArg (fun ys : List ℕ => ys.count i.val)
      (List.take_of_length_le (rationalParetoOwnerWords_length A).le)
  rw [hcount]
  simpa [xs, bundle, List.Vector.get_ofFn,
    Fin.val_inj] using h.symm

/-- The final per-agent word-count predicate is exactly `IsBalanced`. -/
theorem ordinaryOwnerCounts_balanced_iff
    {n m : ℕ} (A : Allocation n m) :
    (∀ i : Fin n,
      ordinaryOwnerPrefixCount A i m = m / n ∨
      ordinaryOwnerPrefixCount A i m = upperSize n m) ↔
      IsBalanced A := by
  simp only [IsBalanced,
    ordinaryOwnerPrefixCount_full_eq_bundle_card]

end FairDivision.FE
