import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
# Integer transportation completion

Any nonnegative integer row deficits and column deficits with equal totals
can be filled by an integer matrix. Pairing the finite sets of row and column
deficit tokens gives a direct constructive existence proof. This is the
finite combinatorial completion used after flooring a fractional assignment
in the manuscript's replication lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A nonnegative integer transportation table with prescribed row and
column sums exists whenever the totals agree. -/
theorem exists_natTransportation
    {I J : Type*} [Fintype I] [Fintype J]
    (r : I → ℕ) (c : J → ℕ)
    (htotal : (∑ i : I, r i) = ∑ j : J, c j) :
    ∃ d : I → J → ℕ,
      (∀ i : I, ∑ j : J, d i j = r i) ∧
      (∀ j : J, ∑ i : I, d i j = c j) := by
  classical
  let RowToken := Σ i : I, Fin (r i)
  let ColToken := Σ j : J, Fin (c j)
  have hcard : Fintype.card RowToken = Fintype.card ColToken := by
    simp [RowToken, ColToken, htotal]
  let e : RowToken ≃ ColToken := Fintype.equivOfCardEq hcard
  let d : I → J → ℕ := fun i j =>
    ∑ t : RowToken, if t.1 = i ∧ (e t).1 = j then 1 else 0
  refine ⟨d, ?_, ?_⟩
  · intro i
    change (∑ j : J, ∑ t : RowToken,
      if t.1 = i ∧ (e t).1 = j then 1 else 0) = r i
    rw [Finset.sum_comm]
    calc
      (∑ t : RowToken, ∑ j : J,
          if t.1 = i ∧ (e t).1 = j then 1 else 0) =
        ∑ t : RowToken, if t.1 = i then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : t.1 = i <;> simp [ht]
      _ = r i := by
        rw [Fintype.sum_sigma]
        calc
          (∑ a : I, ∑ _u : Fin (r a), if a = i then 1 else 0) =
            ∑ a : I, if a = i then r a else 0 := by
              apply Finset.sum_congr rfl
              intro a _
              by_cases ha : a = i <;> simp [ha]
          _ = r i := by simp
  · intro j
    change (∑ i : I, ∑ t : RowToken,
      if t.1 = i ∧ (e t).1 = j then 1 else 0) = c j
    rw [Finset.sum_comm]
    calc
      (∑ t : RowToken, ∑ i : I,
          if t.1 = i ∧ (e t).1 = j then 1 else 0) =
        ∑ t : RowToken, if (e t).1 = j then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : (e t).1 = j <;> simp [ht, and_comm]
      _ = ∑ u : ColToken, if u.1 = j then 1 else 0 := by
        exact Fintype.sum_equiv e _ _ (fun t => rfl)
      _ = c j := by
        rw [Fintype.sum_sigma]
        calc
          (∑ b : J, ∑ _u : Fin (c b), if b = j then 1 else 0) =
            ∑ b : J, if b = j then c b else 0 := by
              apply Finset.sum_congr rfl
              intro b _
              by_cases hb : b = j <;> simp [hb]
          _ = c j := by simp

end FairDivision.FE.Hardness
