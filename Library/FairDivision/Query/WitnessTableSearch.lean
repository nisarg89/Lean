import FairDivision.Query.OrderedWitnessTables
import FairDivision.Finite.DeletionFairness

set_option autoImplicit false

namespace FairDivision.Query

abbrev WitnessTable (n m q : ℕ) :=
  Fin n → {B : Finset (Fin m) // B ∈ nonadaptiveWitnessQueries m q} → ℝ

noncomputable def WitnessTable.value {n m q : ℕ} (table : WitnessTable n m q)
    (observer : Fin n) (B : Finset (Fin m)) : ℝ := by
  classical
  exact if member : B ∈ nonadaptiveWitnessQueries m q then table observer ⟨B, member⟩ else 0

theorem efWitnesses_of_agreement {n m k q : ℕ} {left right : Fin n → Finset (Fin m) → ℝ}
    {A : Allocation n m}
    (agree : ∀ observer B, B ∈ nonadaptiveWitnessQueries m q → left observer B = right observer B)
    (fair : IsEFkkWithWitnesses k (· ∈ nonadaptiveWitnessQueries m q) left A) :
    IsEFkkWithWitnesses k (· ∈ nonadaptiveWitnessQueries m q) right A := by
  intro observer position
  obtain ⟨ownDelete, otherDelete, ownBudget, otherBudget, ownMember, otherMember, order⟩ :=
    fair observer position
  refine ⟨ownDelete, otherDelete, ownBudget, otherBudget, ownMember, otherMember, ?_⟩
  rw [← agree observer _ otherMember, ← agree observer _ ownMember]
  exact order

noncomputable def searchWitnessTable {n m q : ℕ} (intervals k : ℕ)
    (table : WitnessTable n m q) : Option (Allocation n m) := by
  classical
  exact if feasible : ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected intervals A ∧
      IsEFkkWithWitnesses k (· ∈ nonadaptiveWitnessQueries m q) table.value A
    then some (Classical.choose feasible) else none

theorem searchWitnessTable_spec {n m q intervals k : ℕ}
    (valuation : Fin n → Finset (Fin m) → ℝ)
    (feasible : ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected intervals A ∧
      IsEFkkWithWitnesses k (· ∈ nonadaptiveWitnessQueries m q) valuation A) :
    ∃ A : Allocation n m, searchWitnessTable intervals k (q := q)
        (fun observer B => valuation observer B.val) = some A ∧
      IsBalanced A ∧ IsIntervalConnected intervals A ∧
      IsEFkkWithWitnesses k (· ∈ nonadaptiveWitnessQueries m q) valuation A := by
  classical
  let table : WitnessTable n m q := fun observer B => valuation observer B.val
  have agree observer B (member : B ∈ nonadaptiveWitnessQueries m q) :
      table.value observer B = valuation observer B := by
    simp [WitnessTable.value, table, member]
  have tableFeasible : ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected intervals A ∧
      IsEFkkWithWitnesses k (· ∈ nonadaptiveWitnessQueries m q) table.value A := by
    obtain ⟨A, balance, geometry, fair⟩ := feasible
    exact ⟨A, balance, geometry, efWitnesses_of_agreement
      (fun observer B member => (agree observer B member).symm) fair⟩
  obtain ⟨balance, geometry, fair⟩ := Classical.choose_spec tableFeasible
  refine ⟨Classical.choose tableFeasible, ?_, balance, geometry,
    efWitnesses_of_agreement agree fair⟩
  change searchWitnessTable intervals k table = some (Classical.choose tableFeasible)
  unfold searchWitnessTable
  rw [dite_eq_left tableFeasible]

theorem card_witnessTableQueries (n m q : ℕ) :
    Fintype.card (Fin n × ↥(nonadaptiveWitnessQueries m q)) ≤
      n * (3 * (q + 1) * (m + 1)^2) := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Nat.mul_le_mul_left n (card_nonadaptiveWitnessQueries m q)

end FairDivision.Query
