import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakInequalityBasisWitness

/-!
# Exact rational witnesses with explicit finite index maps

An `Equiv` records how a finite system's tagged rows and variables are
numbered. Keeping these maps explicit avoids introducing a noncomputable
choice of an enumeration. The generic full-basis search is exact, but its
determinant scan does not establish a polynomial bit-time bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Search for a rational point of a weak-inequality system with explicitly
numbered rows and variables. -/
def weakIndexedWitnessSearch {r c : ℕ} {I J : Type*} [Fintype J]
    (rows : Fin r ≃ I) (cols : Fin c ≃ J)
    (A : I → J → ℚ) (b : I → ℚ) : Option (J → ℚ) :=
  (weakWitnessSearch (fun k l => A (rows k) (cols l))
    (fun k => b (rows k))).map
    (fun y j => y (cols.symm j))

/-- A returned witness satisfies every tagged rational inequality. -/
theorem weakIndexedWitnessSearch_sound {r c : ℕ} {I J : Type*}
    [Fintype J] (rows : Fin r ≃ I) (cols : Fin c ≃ J)
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ)
    (h : weakIndexedWitnessSearch rows cols A b = some x) :
    ∀ i : I, b i ≤ ∑ j : J, A i j * x j := by
  unfold weakIndexedWitnessSearch at h
  cases hbase : weakWitnessSearch
      (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) with
  | none => simp [hbase] at h
  | some y =>
      have hx : (fun j : J => y (cols.symm j)) = x := by
        simpa [hbase] using h
      rw [← hx]
      have hy := weakWitnessSearch_sound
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

/-- Every feasible tagged system returns some rational vector. -/
theorem weakIndexedWitnessSearch_complete {r c : ℕ} {I J : Type*}
    [Fintype J] (rows : Fin r ≃ I) (cols : Fin c ≃ J)
    (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ)
    (hx : ∀ i : I, b i ≤ ∑ j : J, A i j * x j) :
    weakIndexedWitnessSearch rows cols A b ≠ none := by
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
  have hbase := weakWitnessSearch_complete
    (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) y hy
  unfold weakIndexedWitnessSearch
  cases h : weakWitnessSearch
      (fun k l => A (rows k) (cols l)) (fun k => b (rows k)) with
  | none => exact (hbase h).elim
  | some z => simp [h]

end FairDivision.FE
