import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedWitness

/-! Exact reduced-Cramer weak-system search with explicit finite indices. -/

set_option autoImplicit false

namespace FairDivision.FE

/-- Reduced-Cramer exact witness search for a tagged finite weak system. -/
def weakReducedIndexedWitnessSearch {r c : ℕ} {I J : Type*} [Fintype J]
    (rows : Fin r ≃ I) (cols : Fin c ≃ J)
    (A : I → J → ℚ) (b : I → ℚ) : Option (J → ℚ) :=
  (weakReducedWitnessSearch (fun k l => A (rows k) (cols l))
    (fun k => b (rows k))).map
    (fun y j => y (cols.symm j))

/-- Every returned vector satisfies all tagged weak inequalities. -/
theorem weakReducedIndexedWitnessSearch_sound {r c : ℕ} {I J : Type*}
    [Fintype J] (rows : Fin r ≃ I) (cols : Fin c ≃ J)
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ)
    (h : weakReducedIndexedWitnessSearch rows cols A b = some x) :
    ∀ i : I, b i ≤ ∑ j : J, A i j * x j := by
  unfold weakReducedIndexedWitnessSearch at h
  cases hbase : weakReducedWitnessSearch
      (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) with
  | none => simp [hbase] at h
  | some y =>
      have hx : (fun j : J => y (cols.symm j)) = x := by
        simpa [hbase] using h
      rw [← hx]
      have hy := weakReducedWitnessSearch_sound
        (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) y hbase
      intro i
      obtain ⟨k, rfl⟩ := rows.surjective i
      have hsum :
          (∑ l : Fin c, A (rows k) (cols l) * y l) =
          ∑ j : J, A (rows k) j * y (cols.symm j) := by
        simpa using
          (Equiv.sum_comp cols
            (fun j : J => A (rows k) j * y (cols.symm j)))
      rw [← hsum]
      exact hy k

/-- Every feasible tagged weak system has a reduced-Cramer witness. -/
theorem weakReducedIndexedWitnessSearch_complete {r c : ℕ} {I J : Type*}
    [Fintype J] (rows : Fin r ≃ I) (cols : Fin c ≃ J)
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ)
    (hx : ∀ i : I, b i ≤ ∑ j : J, A i j * x j) :
    weakReducedIndexedWitnessSearch rows cols A b ≠ none := by
  let y : Fin c → ℚ := x ∘ cols
  have hy : WeakFeasible
      (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) y := by
    intro k
    have hsum :
        (∑ l : Fin c, A (rows k) (cols l) * y l) =
        ∑ j : J, A (rows k) j * x j := by
      simpa [y, Function.comp_def] using
        (Equiv.sum_comp cols (fun j : J => A (rows k) j * x j))
    change b (rows k) ≤ ∑ l : Fin c, A (rows k) (cols l) * y l
    rw [hsum]
    exact hx (rows k)
  have hbase := weakReducedWitnessSearch_complete
    (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) y hy
  unfold weakReducedIndexedWitnessSearch
  cases h : weakReducedWitnessSearch
      (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) with
  | none => exact (hbase h).elim
  | some z => simp [h]

end FairDivision.FE
