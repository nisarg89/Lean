import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyProjectionCore

/-! # The same three-account Hall column partition for any interior population -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CopyProjection

attribute [local instance] Classical.propDecidable

/-- Account for one positive-price source-good copy: allowed original
copies, all interior agents, and the actual forbidden-assignment filter.
This is the existing population-partition proof with its value-zero tests
supplied by the market facade. -/
theorem positiveCopy_column_partition {n k L A : ℕ}
    (code : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) ≃ Fin A)
    (mass : Fin A → ℝ) (h0 : ∀ a, 0 ≤ mass a) (hMass : (∑ a, mass a) = 1)
    (F : Fin A → Prop) (N : Finset (Fin n))
    (hOriginal : ∀ i a, i ∉ N → F (code (.inl (.inl (i, a)))))
    (hReference : ∀ i a, F (code (.inl (.inr (i, a))))) :
    (1 : ℝ) ≤
      (∑ i : Fin n, ∑ a : Fin k, if i ∈ N then mass (code (.inl (.inl (i, a)))) else 0) +
      (∑ i : Fin n, ∑ t : Fin L, mass (code (.inr (i, t)))) +
      (∑ a : Fin A, if F a then mass a else 0) := by
  classical
  let allowed : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) → ℝ := fun b =>
    match b with
    | .inl (.inl (i, _)) => if i ∈ N then mass (code b) else 0
    | _ => 0
  let interior : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) → ℝ := fun b =>
    match b with
    | .inr _ => mass (code b)
    | _ => 0
  let forbidden : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) → ℝ := fun b =>
    if F (code b) then mass (code b) else 0
  have hForbidden0 (b) : 0 ≤ forbidden b := by
    dsimp [forbidden]
    split_ifs
    · exact h0 _
    · exact le_rfl
  have hPoint (b) : mass (code b) ≤ allowed b + interior b + forbidden b := by
    rcases b with ((⟨i, a⟩ | ⟨i, a⟩) | ⟨i, t⟩)
    · by_cases hi : i ∈ N
      · simp only [allowed, interior, if_pos hi, add_zero]
        linarith [hForbidden0 (.inl (.inl (i, a)))]
      · simp [allowed, interior, forbidden, hi, hOriginal i a hi]
    · simp [allowed, interior, forbidden, hReference i a]
    · simp only [allowed, interior, zero_add]
      linarith [hForbidden0 (.inr (i, t))]
  have hColumn := (Equiv.sum_comp code mass).trans hMass
  have hSum :
      (∑ b, mass (code b)) ≤ (∑ b, allowed b) + (∑ b, interior b) + (∑ b, forbidden b) := by
    calc
      _ ≤ ∑ b, (allowed b + interior b + forbidden b) :=
        Finset.sum_le_sum (fun b _ => hPoint b)
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hAllowed : (∑ b, allowed b) =
      ∑ i : Fin n, ∑ a : Fin k, if i ∈ N then mass (code (.inl (.inl (i, a)))) else 0 := by
    simp only [allowed, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.sum_const_zero, add_zero]
  have hInterior : (∑ b, interior b) =
      ∑ i : Fin n, ∑ t : Fin L, mass (code (.inr (i, t))) := by
    simp [interior, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hForbidden : (∑ b, forbidden b) = ∑ a : Fin A, if F a then mass a else 0 :=
    Equiv.sum_comp code (fun a => if F a then mass a else 0)
  rw [hAllowed, hInterior, hForbidden] at hSum
  exact hColumn ▸ hSum

end FairDivision.FE.Hardness.CopyProjection
