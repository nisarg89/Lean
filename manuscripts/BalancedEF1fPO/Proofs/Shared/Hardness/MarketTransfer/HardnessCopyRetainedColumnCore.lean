import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyProjectionCore

/-! # Shared retained copied-column accounting, independent of the interior count -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CopyProjection

attribute [local instance] Classical.propDecidable

noncomputable def retainedCopyMass {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ)
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ) (g : Fin n) (c : Fin k) : ℝ := by
  classical
  exact (∑ i : Fin n, ∑ a : Fin k, if q g = 0 ∨ 0 < u i g then original i a g c else 0) +
    (∑ i : Fin n, ∑ t : Fin L, if q g = 0 ∨ 0 < u i g then interior i t g c else 0)

/-- The original exact k-to-one retained-column identity, shared once. -/
theorem retained_columnMass_scaled {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ)
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ) (hk : 0 < k) (g : Fin n) :
    (k : ℝ) * (∑ i, retained u q (projected original interior) i g) =
      ∑ c : Fin k, retainedCopyMass original interior u q g c := by
  classical
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk)
  have hPoint (i : Fin n) :
      (k : ℝ) * retained u q (projected original interior) i g =
        ∑ c : Fin k, if q g = 0 ∨ 0 < u i g then
          ((∑ a : Fin k, original i a g c) + (∑ t : Fin L, interior i t g c)) else 0 := by
    by_cases hAllow : q g = 0 ∨ 0 < u i g
    · simp only [retained, if_pos hAllow, projected]
      field_simp [hk0]
    · simp [retained, hAllow]
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, ∑ c : Fin k, if q g = 0 ∨ 0 < u i g then
        ((∑ a : Fin k, original i a g c) + (∑ t : Fin L, interior i t g c)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact hPoint i
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      unfold retainedCopyMass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hAllow : q g = 0 ∨ 0 < u i g <;> simp [hAllow]

/-- The original retained-or-forbidden account proof. Only the actual
market tests for excluded original/reference/interior rows are supplied. -/
theorem retained_or_forbidden {n k L A : ℕ}
    (code : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) ≃ Fin A)
    (mass : Fin A → ℝ) (h0 : ∀ a, 0 ≤ mass a) (hMass : (∑ a, mass a) = 1)
    (P : Fin n → Prop) (F : Fin A → Prop)
    (hOriginal : ∀ i a, ¬ P i → F (code (.inl (.inl (i, a)))))
    (hReference : ∀ i a, F (code (.inl (.inr (i, a)))))
    (hInterior : ∀ i t, ¬ P i → F (code (.inr (i, t)))) :
    (1 : ℝ) ≤
      (∑ i : Fin n, ∑ a : Fin k, if P i then mass (code (.inl (.inl (i, a)))) else 0) +
      (∑ i : Fin n, ∑ t : Fin L, if P i then mass (code (.inr (i, t))) else 0) +
      (∑ a : Fin A, if F a then mass a else 0) := by
  classical
  let allowed : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) → ℝ := fun b =>
    match b with
    | .inl (.inl (i, _)) => if P i then mass (code b) else 0
    | .inr (i, _) => if P i then mass (code b) else 0
    | _ => 0
  let forbidden : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) → ℝ := fun b =>
    if F (code b) then mass (code b) else 0
  have hForbidden0 (b) : 0 ≤ forbidden b := by
    dsimp [forbidden]
    split_ifs
    · exact h0 _
    · exact le_rfl
  have hPoint (b) : mass (code b) ≤ allowed b + forbidden b := by
    rcases b with ((⟨i, a⟩ | ⟨i, a⟩) | ⟨i, t⟩)
    · by_cases hi : P i
      · simp only [allowed, if_pos hi]
        linarith [hForbidden0 (.inl (.inl (i, a)))]
      · simp [allowed, forbidden, hi, hOriginal i a hi]
    · simp [allowed, forbidden, hReference i a]
    · by_cases hi : P i
      · simp only [allowed, if_pos hi]
        linarith [hForbidden0 (.inr (i, t))]
      · simp [allowed, forbidden, hi, hInterior i t hi]
  have hColumn := (Equiv.sum_comp code mass).trans hMass
  have hSum : (∑ b, mass (code b)) ≤ (∑ b, allowed b) + (∑ b, forbidden b) := by
    calc
      _ ≤ ∑ b, (allowed b + forbidden b) := Finset.sum_le_sum (fun b _ => hPoint b)
      _ = _ := Finset.sum_add_distrib
  have hAllowed : (∑ b, allowed b) =
      (∑ i : Fin n, ∑ a : Fin k, if P i then mass (code (.inl (.inl (i, a)))) else 0) +
      (∑ i : Fin n, ∑ t : Fin L, if P i then mass (code (.inr (i, t))) else 0) := by
    simp only [allowed, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.sum_const_zero, add_zero]
  have hForbidden : (∑ b, forbidden b) = ∑ a : Fin A, if F a then mass a else 0 :=
    Equiv.sum_comp code (fun a => if F a then mass a else 0)
  rw [hAllowed, hForbidden] at hSum
  exact hColumn ▸ hSum

/-- The existing deficit rearrangement after summing the k copied columns. -/
theorem copiedColumn_deficit_le {k : ℕ} (retainedMass forbiddenMass : Fin k → ℝ)
    (sourceColumn : ℝ)
    (hScale : (k : ℝ) * sourceColumn = ∑ c, retainedMass c)
    (hCover : ∀ c, 1 ≤ retainedMass c + forbiddenMass c) :
    (k : ℝ) * (1 - sourceColumn) ≤ ∑ c, forbiddenMass c := by
  have hSum : (k : ℝ) ≤ (∑ c, retainedMass c) + ∑ c, forbiddenMass c := by
    have h : (∑ _c : Fin k, (1 : ℝ)) ≤ ∑ c, (retainedMass c + forbiddenMass c) :=
      Finset.sum_le_sum (fun c _ => hCover c)
    simpa [Finset.sum_add_distrib] using h
  linarith

end FairDivision.FE.Hardness.CopyProjection
