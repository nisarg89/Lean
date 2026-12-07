import FairDivision.Markets.Matching.DivisibleSupportedFace

/-!
# Reducing signed divisible values to positive values

The FE manuscript obtains balanced EF and PO fractional existence for
mixed manna from the positive-goods theorem by adding one constant to
all item values of each agent. Exact row masses make the added utility
identical for every bundle from a fixed observer's perspective. This
module formalizes the comparison invariance and the conditional bridge
to the positive-goods existence theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Agentwise constant shift of singleton values. -/
def shiftDivisibleValues {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (K : Fin n → ℝ) :
    Fin n → Fin m → ℝ := fun i g => v i g + K i

/-- Each observer values every equal-mass row `K_i·m/n` more after shifting. -/
theorem fractional_bundle_value_shift {n m : ℕ}
    (v x : Fin n → Fin m → ℝ) (K : Fin n → ℝ)
    (hx : IsEqualMassFractional x) (i j : Fin n) :
    (∑ g : Fin m, x j g * shiftDivisibleValues v K i g) =
      (∑ g : Fin m, x j g * v i g) +
        K i * ((m : ℝ) / (n : ℝ)) := by
  simp only [shiftDivisibleValues, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hx.2.2 j, mul_comm]

/-- Agentwise constant shifts leave all exact envy comparisons unchanged. -/
theorem divisibleEF_shift_iff {n m : ℕ}
    (v x : Fin n → Fin m → ℝ) (K : Fin n → ℝ)
    (hx : IsEqualMassFractional x) :
    IsDivisibleEF (shiftDivisibleValues v K) x ↔ IsDivisibleEF v x := by
  constructor
  · intro h i j
    have hij := fractional_bundle_value_shift v x K hx i j
    have hii := fractional_bundle_value_shift v x K hx i i
    have hshift := h i j
    unfold fractionalValue at hshift ⊢
    rw [hij, hii] at hshift
    linarith
  · intro h i j
    have hij := fractional_bundle_value_shift v x K hx i j
    have hii := fractional_bundle_value_shift v x K hx i i
    have horig := h i j
    unfold fractionalValue at horig ⊢
    rw [hij, hii]
    linarith

/-- Agentwise shifts leave the Pareto relation inside the equal-mass
polytope unchanged. -/
theorem divisiblePO_shift_iff {n m : ℕ}
    (v x : Fin n → Fin m → ℝ) (K : Fin n → ℝ)
    (hx : IsEqualMassFractional x) :
    IsDivisiblePO (shiftDivisibleValues v K) x ↔ IsDivisiblePO v x := by
  constructor
  · intro h y hy ⟨hweak, i, hstrict⟩
    apply h y hy
    constructor
    · intro j
      have hxx := fractional_bundle_value_shift v x K hx j j
      have hyy := fractional_bundle_value_shift v y K hy j j
      have hj := hweak j
      unfold fractionalValue at *
      linarith
    · refine ⟨i, ?_⟩
      have hxx := fractional_bundle_value_shift v x K hx i i
      have hyy := fractional_bundle_value_shift v y K hy i i
      unfold fractionalValue at *
      linarith
  · intro h y hy ⟨hweak, i, hstrict⟩
    apply h y hy
    constructor
    · intro j
      have hxx := fractional_bundle_value_shift v x K hx j j
      have hyy := fractional_bundle_value_shift v y K hy j j
      have hj := hweak j
      unfold fractionalValue at *
      linarith
    · refine ⟨i, ?_⟩
      have hxx := fractional_bundle_value_shift v x K hx i i
      have hyy := fractional_bundle_value_shift v y K hy i i
      unfold fractionalValue at *
      linarith

/-- A positive shift exists for every signed additive table, even when the
item set is empty. -/
noncomputable def positiveDivisibleShift {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  1 + ∑ g : Fin m, |v i g|

theorem shiftedDivisibleValues_pos {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n) (g : Fin m) :
    0 < shiftDivisibleValues v (positiveDivisibleShift v) i g := by
  have hsingle : |v i g| ≤ ∑ h : Fin m, |v i h| :=
    Finset.single_le_sum (fun h _ => abs_nonneg (v i h)) (Finset.mem_univ g)
  unfold shiftDivisibleValues positiveDivisibleShift
  have hneg := neg_le_abs (v i g)
  linarith

/-- The manuscript's signed-value reduction, conditional only on the
positive-goods equal-mass EF+PO existence theorem. -/
theorem exists_divisibleEFPO_of_positive_case {n m : ℕ}
    (hpositive : ∀ w : Fin n → Fin m → ℝ,
      (∀ i g, 0 < w i g) →
        ∃ x : Fin n → Fin m → ℝ,
          IsEqualMassFractional x ∧ IsDivisibleEF w x ∧ IsDivisiblePO w x)
    (v : Fin n → Fin m → ℝ) :
    ∃ x : Fin n → Fin m → ℝ,
      IsEqualMassFractional x ∧ IsDivisibleEF v x ∧ IsDivisiblePO v x := by
  obtain ⟨x, hx, hef, hpo⟩ := hpositive
    (shiftDivisibleValues v (positiveDivisibleShift v))
    (shiftedDivisibleValues_pos v)
  refine ⟨x, hx, ?_, ?_⟩
  · exact (divisibleEF_shift_iff v x (positiveDivisibleShift v) hx).mp hef
  · exact (divisiblePO_shift_iff v x (positiveDivisibleShift v) hx).mp hpo

end FairDivision.FE
