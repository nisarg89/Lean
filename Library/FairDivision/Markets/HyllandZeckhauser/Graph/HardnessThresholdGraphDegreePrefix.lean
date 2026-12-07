import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNumericDegrees
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prefix-sum invariant for costed FE graph-degree scans

The machine scans a row or column of the canonical dense edge array.
These natural-number prefixes increase by exactly the next edge word
and never exceed the corresponding promised degree, hence all
intermediate accumulators fit into a constant-size word.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

def outDegreePrefix (n : ℕ) (edges : List ℕ)
    (u : Fin n) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, edges.getD (u.val * n + j) 0

def inDegreePrefix (n : ℕ) (edges : List ℕ)
    (v : Fin n) (i : ℕ) : ℕ :=
  ∑ u ∈ Finset.range i, edges.getD (u * n + v.val) 0

theorem outDegreePrefix_zero (n : ℕ) (edges : List ℕ)
    (u : Fin n) :
    outDegreePrefix n edges u 0 = 0 := by
  simp [outDegreePrefix]

theorem inDegreePrefix_zero (n : ℕ) (edges : List ℕ)
    (v : Fin n) :
    inDegreePrefix n edges v 0 = 0 := by
  simp [inDegreePrefix]

theorem outDegreePrefix_succ (n : ℕ) (edges : List ℕ)
    (u : Fin n) (i : ℕ) :
    outDegreePrefix n edges u (i + 1) =
      outDegreePrefix n edges u i +
        edges.getD (u.val * n + i) 0 := by
  simp [outDegreePrefix, Finset.sum_range_succ]

theorem inDegreePrefix_succ (n : ℕ) (edges : List ℕ)
    (v : Fin n) (i : ℕ) :
    inDegreePrefix n edges v (i + 1) =
      inDegreePrefix n edges v i +
        edges.getD (i * n + v.val) 0 := by
  simp [inDegreePrefix, Finset.sum_range_succ]

theorem outDegreePrefix_mono (n : ℕ) (edges : List ℕ)
    (u : Fin n) {i j : ℕ} (hij : i ≤ j) :
    outDegreePrefix n edges u i ≤
      outDegreePrefix n edges u j := by
  unfold outDegreePrefix
  exact Finset.sum_le_sum_of_subset
    (Finset.range_subset_range.mpr hij)

theorem inDegreePrefix_mono (n : ℕ) (edges : List ℕ)
    (v : Fin n) {i j : ℕ} (hij : i ≤ j) :
    inDegreePrefix n edges v i ≤
      inDegreePrefix n edges v j := by
  unfold inDegreePrefix
  exact Finset.sum_le_sum_of_subset
    (Finset.range_subset_range.mpr hij)

/-- The completed row scan is the direct finite-index outdegree sum. -/
theorem outDegreePrefix_full (n : ℕ) (edges : List ℕ)
    (u : Fin n) :
    outDegreePrefix n edges u n =
      numericOutDegree n edges u := by
  unfold outDegreePrefix numericOutDegree
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_comm, Nat.mul_comm] using
    (Fin.sum_univ_eq_sum_range
      (fun j : ℕ => edges.getD (u.val * n + j) 0) n).symm

/-- The completed column scan is the direct finite-index indegree sum. -/
theorem inDegreePrefix_full (n : ℕ) (edges : List ℕ)
    (v : Fin n) :
    inDegreePrefix n edges v n =
      numericInDegree n edges v := by
  unfold inDegreePrefix numericInDegree
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_comm, Nat.mul_comm] using
    (Fin.sum_univ_eq_sum_range
      (fun u : ℕ => edges.getD (u * n + v.val) 0) n).symm

/-- On an admissible canonical graph every partial degree scan is at
most two, including prefixes before the final edge. -/
theorem canonicalDegreePrefixes_le_two {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (i : ℕ) (hi : i ≤ n) :
    (∀ u : Fin n,
      outDegreePrefix n (graphEdgeWords G) u i ≤ 2) ∧
    (∀ v : Fin n,
      inDegreePrefix n (graphEdgeWords G) v i ≤ 2) := by
  obtain ⟨hout, hin⟩ := numericDegreeWords_admissible G hG
  refine ⟨fun u => ?_, fun v => ?_⟩
  · calc
      outDegreePrefix n (graphEdgeWords G) u i ≤
          outDegreePrefix n (graphEdgeWords G) u n :=
        outDegreePrefix_mono n _ u hi
      _ = numericOutDegree n (graphEdgeWords G) u :=
        outDegreePrefix_full n _ u
      _ ≤ 2 := hout u
  · calc
      inDegreePrefix n (graphEdgeWords G) v i ≤
          inDegreePrefix n (graphEdgeWords G) v n :=
        inDegreePrefix_mono n _ v hi
      _ = numericInDegree n (graphEdgeWords G) v :=
        inDegreePrefix_full n _ v
      _ ≤ 2 := hin v

end FairDivision.FE.Hardness
