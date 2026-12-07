import Mathlib.Tactic

/-!
# Polynomially bounded replication count

The manuscript chooses `Q` above two thresholds. With fixed rational
hardness constants, integer ceilings of those fixed thresholds become
absolute integers `E,C`, and the formula below is quadratic in the source
agent count. This is the numeric part of the size bound; an executable
instance transformation and its bit-cost proof remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Any two fixed real thresholds admit fixed natural upper bounds.
When the hardness constants are rational, these naturals can be computed
once from those constants; this lemma only records their existence. -/
theorem exists_fixedReplicationBounds (e c : ℝ) :
    ∃ E C : ℕ, 12 / e ≤ (E : ℝ) ∧ 2 / c ≤ (C : ℝ) := by
  obtain ⟨E, hE⟩ := exists_nat_ge (12 / e)
  obtain ⟨C, hC⟩ := exists_nat_ge (2 / c)
  exact ⟨E, C, hE, hC⟩

/-- An explicit quadratic replication count for fixed integer parameters. -/
def replicationCount (A E C : ℕ) : ℕ := 1 + E + C * A * A

theorem replicationCount_pos (A E C : ℕ) :
    0 < replicationCount A E C := by
  unfold replicationCount
  omega

/-- The explicit quadratic count meets both manuscript thresholds whenever
`E` and `C` dominate the two fixed real constants. -/
theorem replicationCount_thresholds
    (A E C : ℕ) (e c : ℝ)
    (hE : 12 / e ≤ (E : ℝ)) (hC : 2 / c ≤ (C : ℝ)) :
    12 / e ≤ (replicationCount A E C : ℝ) ∧
      2 * (A : ℝ) ^ 2 / c ≤ (replicationCount A E C : ℝ) := by
  have hEA : E ≤ replicationCount A E C := by
    unfold replicationCount
    omega
  have hCA : C * A * A ≤ replicationCount A E C := by
    unfold replicationCount
    omega
  have hCastE : (E : ℝ) ≤ (replicationCount A E C : ℝ) := by
    exact_mod_cast hEA
  have hCastC : (C : ℝ) * (A : ℝ) ^ 2 ≤
      (replicationCount A E C : ℝ) := by
    have h : ((C * A * A : ℕ) : ℝ) ≤
        (replicationCount A E C : ℝ) := by exact_mod_cast hCA
    simpa only [Nat.cast_mul, pow_two, mul_assoc] using h
  constructor
  · exact hE.trans hCastE
  · have hscaled := mul_le_mul_of_nonneg_right hC (sq_nonneg (A : ℝ))
    have hident : 2 * (A : ℝ) ^ 2 / c = (2 / c) * (A : ℝ) ^ 2 := by ring
    rw [hident]
    exact hscaled.trans hCastC

/-- One pair of absolute integer constants works for every market size. -/
theorem exists_uniformReplicationParameters (e c : ℝ) :
    ∃ E C : ℕ, ∀ A : ℕ,
      0 < replicationCount A E C ∧
      12 / e ≤ (replicationCount A E C : ℝ) ∧
      2 * (A : ℝ) ^ 2 / c ≤ (replicationCount A E C : ℝ) := by
  obtain ⟨E, C, hE, hC⟩ := exists_fixedReplicationBounds e c
  refine ⟨E, C, ?_⟩
  intro A
  exact ⟨replicationCount_pos A E C,
    (replicationCount_thresholds A E C e c hE hC).1,
    (replicationCount_thresholds A E C e c hE hC).2⟩

end FairDivision.FE.Hardness
