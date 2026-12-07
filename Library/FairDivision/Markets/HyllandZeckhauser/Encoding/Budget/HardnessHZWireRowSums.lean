import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZWireHighNumerics

/-!
# Two-group utility and spending identities for an HZ wire row

A wire buyer values exactly two disjoint groups, at one half and one.
No-zero-value expenditure removes every other good from her budget sum.
These finite-sum identities are independent of the market's tagged encoding.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A wire row's utility is its high mass plus half its low mass. -/
theorem hzWireValue_eq_twoGroupMasses {A : ℕ}
    (y u : Fin A → ℝ) (L H : Finset (Fin A))
    (hdisj : Disjoint L H)
    (hu : ∀ g, u g =
      if g ∈ L then 1 / 2 else if g ∈ H then 1 else 0) :
    (∑ g : Fin A, y g * u g) =
      (∑ g ∈ H, y g) + (1 / 2) * (∑ g ∈ L, y g) := by
  classical
  calc
    (∑ g : Fin A, y g * u g) =
        ∑ g : Fin A,
          ((if g ∈ L then y g * (1 / 2) else 0) +
          (if g ∈ H then y g else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hu g]
      by_cases hgL : g ∈ L
      · have hgH : g ∉ H :=
          fun h => (Finset.disjoint_left.mp hdisj) hgL h
        simp [hgL, hgH]
      · by_cases hgH : g ∈ H <;> simp [hgL, hgH]
    _ = (∑ g ∈ H, y g) + (1 / 2) * (∑ g ∈ L, y g) := by
      simp [Finset.sum_add_distrib, Finset.sum_ite,
        ← Finset.sum_mul]
      ring

/-- When all unapproved purchases have zero expenditure, the wire buyer's
whole budget equals the low- and high-group expenditure. -/
theorem hzWireSpending_eq_twoGroupMasses {A : ℕ}
    (y p : Fin A → ℝ) (L H : Finset (Fin A))
    (hdisj : Disjoint L H) (q P : ℝ)
    (hpL : ∀ g ∈ L, p g = q)
    (hpH : ∀ g ∈ H, p g = P)
    (houtside : ∀ g, g ∉ L → g ∉ H → y g * p g = 0) :
    (∑ g : Fin A, y g * p g) =
      P * (∑ g ∈ H, y g) + q * (∑ g ∈ L, y g) := by
  classical
  calc
    (∑ g : Fin A, y g * p g) =
        ∑ g : Fin A,
          ((if g ∈ L then y g * q else 0) +
          (if g ∈ H then y g * P else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases hgL : g ∈ L
      · have hgH : g ∉ H :=
          fun h => (Finset.disjoint_left.mp hdisj) hgL h
        simp [hgL, hgH, hpL g hgL]
      · by_cases hgH : g ∈ H
        · simp [hgL, hgH, hpH g hgH]
        · simp [hgL, hgH, houtside g hgL hgH]
    _ = P * (∑ g ∈ H, y g) + q * (∑ g ∈ L, y g) := by
      simp [Finset.sum_add_distrib, Finset.sum_ite,
        ← Finset.sum_mul]
      ring

end FairDivision.FE.Hardness
