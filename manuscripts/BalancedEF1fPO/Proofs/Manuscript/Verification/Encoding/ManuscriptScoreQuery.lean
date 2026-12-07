import BalancedEF1fPO.Proofs.Shared.Pricing.VertexAllocationOracle
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotBridge
import FairDivision.Finite.BalancedExistence
import FairDivision.Finite.ProjectedAllocation

/-! The same exact signed-rank allocation program serves the manuscript's balanced vertex. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ManuscriptScoreQuery
open FairDivision.Optimization

/-- The rounded quotas impose exactly balance, including under exact divisibility. -/
theorem feasible_iff {n m : ℕ} (hn : 0 < n) (A : Allocation n m) :
    Interval.IntegralFeasible (m / n : ℕ) (m / n + 1 : ℕ) A ↔ IsBalanced A := by
  constructor
  · intro feasible
    have lower (i : Fin n) : m / n ≤ (bundle A i).card := by exact_mod_cast (feasible i).1
    have upper (i : Fin n) : (bundle A i).card ≤ m / n + 1 := by exact_mod_cast (feasible i).2
    intro i
    by_cases divisible : n ∣ m
    · exact Or.inl (exact_bundle_card_of_divisible hn A divisible lower i)
    · have rem : m % n ≠ 0 := fun zero => divisible (Nat.dvd_of_mod_eq_zero zero)
      rw [upperSize, if_neg rem]
      have lo := lower i
      have hi := upper i
      omega
  · intro balanced i
    have cap : m / n ≤ upperSize n m ∧ upperSize n m ≤ m / n + 1 := by
      unfold upperSize
      split <;> omega
    have lo : m / n ≤ (bundle A i).card := by rcases balanced i with count | count <;> omega
    have hi : (bundle A i).card ≤ m / n + 1 := by rcases balanced i with count | count <;> omega
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

/-- The polynomial owner oracle supplies an exact score-maximizing signed slot witness. -/
theorem returned {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ) (weights : Fin n → ℚ)
    (p : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps) :
    let packet := Interval.VertexInputs.input (m / n) (m / n + 1) v weights p eps
    ∃ S : SpernerSignedSlotAssignment n m,
      Interval.VertexAllocationOracle.ownerBits packet = allocationBits S.allocation ∧ S.Feasible p ∧
      ∀ T : SpernerSignedSlotAssignment n m, T.Feasible p →
        spernerSignedSlotScore v weights p eps T ≤ spernerSignedSlotScore v weights p eps S := by
  obtain ⟨initial, balanced⟩ := exists_balanced_allocation n m hn
  obtain ⟨A, word, feasible, best⟩ := Interval.VertexAllocationOracle.correct
    (m / n) (m / n) (Nat.le_succ _) v weights p eps heps
    ⟨initial, (feasible_iff hn initial).mpr balanced⟩
  let valid := (feasible_iff hn A).mp feasible
  let S := spernerSortedSlotAssignment p A valid
  have owner : S.allocation = A := spernerSortedSlotAssignment_allocation p A valid
  refine ⟨S, by rw [owner]; exact word, spernerSortedSlotAssignment_feasible p A valid, ?_⟩
  intro T ht
  have optimal := best T.allocation ((feasible_iff hn T.allocation).mpr ht.2.2)
  change balancedScore (fun i g => (v i g : ℝ)) (fun i => (weights i : ℝ))
    (fun g => (p g : ℝ)) (eps : ℝ) T.allocation ≤
      balancedScore (fun i g => (v i g : ℝ)) (fun i => (weights i : ℝ))
        (fun g => (p g : ℝ)) (eps : ℝ) A at optimal
  have compare : (spernerSignedSlotScore v weights p eps T : ℝ) ≤
      (spernerSignedSlotScore v weights p eps S : ℝ) := calc
    _ ≤ balancedScore (fun i g => (v i g : ℝ)) (fun i => (weights i : ℝ))
        (fun g => (p g : ℝ)) (eps : ℝ) T.allocation :=
      spernerSignedSlotScore_cast_le_balancedScore v weights p eps heps T ht
    _ ≤ balancedScore (fun i g => (v i g : ℝ)) (fun i => (weights i : ℝ))
        (fun g => (p g : ℝ)) (eps : ℝ) A := optimal
    _ = _ := (spernerSortedSlotScore_cast_eq_balancedScore v weights p eps A valid).symm
  exact_mod_cast compare

end FairDivision.FE.MixedManna.ManuscriptScoreQuery
