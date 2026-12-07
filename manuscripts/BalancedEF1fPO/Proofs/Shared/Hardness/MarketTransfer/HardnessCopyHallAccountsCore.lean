import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyHallCapacityCore

/-! # Shared finite accounts in the manuscript's copied-good Hall count -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CopyProjection

/-- The original allowed-population indicator rewrite, shared once. -/
theorem allowedPopulation_sum {n k : ℕ} (R : Fin n → Fin k → ℝ) (N : Finset (Fin n)) :
    (∑ i : Fin n, ∑ a : Fin k, if i ∈ N then R i a else 0) =
      ∑ i ∈ N, ∑ a : Fin k, R i a := by
  classical
  calc
    _ = ∑ i : Fin n, if i ∈ N then (∑ a : Fin k, R i a) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = _ := by simp [Finset.sum_ite]

/-- The original three-account summation, with only the actual capacity
bounds exposed. This preserves the literal k*|J| count. -/
theorem copiedAccounts_mass_le {n k : ℕ} (J : Finset (Fin n))
    (original interior forbidden : Fin n → Fin k → ℝ) (O I B : ℝ)
    (hColumn : ∀ g ∈ J, ∀ c, 1 ≤ original g c + interior g c + forbidden g c)
    (hOriginal : (∑ g ∈ J, ∑ c : Fin k, original g c) ≤ O)
    (hInterior : (∑ g ∈ J, ∑ c : Fin k, interior g c) ≤ I)
    (hForbidden : (∑ g ∈ J, ∑ c : Fin k, forbidden g c) ≤ B) :
    (J.card : ℝ) * (k : ℝ) ≤ O + I + B := by
  have hParts : (∑ g ∈ J, ∑ _c : Fin k, (1 : ℝ)) ≤
      ∑ g ∈ J, ∑ c : Fin k, (original g c + interior g c + forbidden g c) := by
    apply Finset.sum_le_sum
    intro g hg
    exact Finset.sum_le_sum (fun c _ => hColumn g hg c)
  simp only [Finset.sum_add_distrib] at hParts
  have hCount : (∑ g ∈ J, ∑ _c : Fin k, (1 : ℝ)) = (J.card : ℝ) * (k : ℝ) := by simp
  rw [hCount] at hParts
  linarith

/-- The original forbidden-subset proof, with the actual good codec supplied. -/
theorem copiedSubset_total_le {n k U Z A : ℕ}
    (code : (((Fin n × Fin k) ⊕ Fin U) ⊕ Fin Z) ≃ Fin A)
    (F : Fin A → Fin A → ℝ) (hF : ∀ a g, 0 ≤ F a g) (J : Finset (Fin n)) :
    (∑ g ∈ J, ∑ c : Fin k, ∑ a : Fin A, F a (code (.inl (.inl (g, c))))) ≤
      ∑ a : Fin A, ∑ g : Fin A, F a g := by
  have hRow (a : Fin A) :
      (∑ g ∈ J, ∑ c : Fin k, F a (code (.inl (.inl (g, c))))) ≤ ∑ g : Fin A, F a g := by
    have hSubset : (∑ g ∈ J, ∑ c : Fin k, F a (code (.inl (.inl (g, c))))) ≤
        ∑ g : Fin n, ∑ c : Fin k, F a (code (.inl (.inl (g, c)))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ J
      · intro g _ _
        exact Finset.sum_nonneg (fun c _ => hF _ _)
    have hAll := Equiv.sum_comp code (F a)
    have hUniversal : 0 ≤ ∑ h : Fin U, F a (code (.inl (.inr h))) :=
      Finset.sum_nonneg (fun h _ => hF _ _)
    have hZero : 0 ≤ ∑ h : Fin Z, F a (code (.inr h)) :=
      Finset.sum_nonneg (fun h _ => hF _ _)
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at hAll
    linarith
  have hSwap :
      (∑ g ∈ J, ∑ c : Fin k, ∑ a : Fin A, F a (code (.inl (.inl (g, c))))) =
      ∑ a : Fin A, ∑ g ∈ J, ∑ c : Fin k, F a (code (.inl (.inl (g, c)))) := by
    calc
      _ = ∑ g ∈ J, ∑ a : Fin A, ∑ c : Fin k, F a (code (.inl (.inl (g, c)))) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  rw [hSwap]
  exact Finset.sum_le_sum (fun a _ => hRow a)

end FairDivision.FE.Hardness.CopyProjection
