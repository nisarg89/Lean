import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotResidualBits

/-!
# Input-height bound for selected valuation sums in FE query rows

A fixed signed-slot assignment selects one agent for each item. Every partial
sum of those selected rational values has the same table denominator. Its
canonical numerator and denominator therefore have polynomial binary length
in the input, uniformly over the selected agents and item subset. This is the
common-denominator step used by the fixed-sign slot score; summing separate
rational additions would give a needlessly exponential recurrence.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A fixed agent choice for every item, summed over any item subset. -/
def spernerSelectedTableSum {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (agent : Fin m → Fin n)
    (s : Finset (Fin m)) : ℚ :=
  ∑ g ∈ s, v (agent g) g

/-- The selected sum has the valuation table's single common denominator. -/
theorem spernerSelectedTableSum_eq_integer_div {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (agent : Fin m → Fin n)
    (s : Finset (Fin m)) :
    spernerSelectedTableSum v agent s =
      ((∑ g ∈ s, rationalTableNum v (agent g) g : ℤ) : ℚ) /
        (rationalTableDen v : ℚ) := by
  have hD : (rationalTableDen v : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (rationalTableDen_pos v))
  have hentry (g : Fin m) :
      v (agent g) g =
        (rationalTableNum v (agent g) g : ℚ) /
          (rationalTableDen v : ℚ) := by
    have hreal := rationalTableNum_real_eq v (agent g) g
    have hrat :
        (rationalTableNum v (agent g) g : ℚ) =
          (rationalTableDen v : ℚ) * v (agent g) g := by
      exact_mod_cast hreal
    apply (eq_div_iff hD).2
    simpa only [mul_comm] using hrat.symm
  unfold spernerSelectedTableSum
  simp_rw [hentry]
  push_cast
  rw [Finset.sum_div]

/-- A selected table sum is short independently of the fixed slot map and
subset, because its integer numerator has at most `m` bounded summands. -/
theorem sparseRatBits_spernerSelectedTableSum_le_inputBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (agent : Fin m → Fin n)
    (s : Finset (Fin m)) :
    sparseRatBits (spernerSelectedTableSum v agent s) ≤
      Nat.size m + 2 + 3 * rationalTableInputBits v := by
  let z : ℤ := ∑ g ∈ s, rationalTableNum v (agent g) g
  let D : ℕ := rationalTableDen v
  have hraw :
      sparseRatBits (spernerSelectedTableSum v agent s) ≤
        Nat.size z.natAbs + Nat.size D := by
    exact rational_num_den_size_le_raw
      (spernerSelectedTableSum v agent s) z D
      (rationalTableDen_pos v)
      (spernerSelectedTableSum_eq_integer_div v agent s)
  have hz : z.natAbs ≤ m * rationalTableValueBound v := by
    exact integerFiniteSum_natAbs_le
      (fun g => rationalTableNum v (agent g) g) s
      (rationalTableValueBound v)
      (fun g => rationalTableNum_natAbs_le_valueBound v (agent g) g)
  have hzbits : Nat.size z.natAbs ≤
      Nat.size m + Nat.size (rationalTableValueBound v) := by
    exact (Nat.size_le_size hz).trans (natSize_mul_le _ _)
  have hB := natSize_rationalTableValueBound_le_inputBits v
  have hD := natSize_rationalTableDen_le_inputBits v
  dsimp only [D] at hraw
  omega


/-- A fixed scalar does not destroy the polynomial input-height bound for
a selected valuation sum. The later score coefficients use this with `rho`
and with `1-n*rho`. -/
theorem sparseRatBits_mul_spernerSelectedTableSum_le_inputBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (agent : Fin m → Fin n)
    (s : Finset (Fin m)) (a : ℚ) :
    sparseRatBits (a * spernerSelectedTableSum v agent s) ≤
      sparseRatBits a + Nat.size m + 2 +
        3 * rationalTableInputBits v := by
  have hmul := sparseRatMul_bits a
    (spernerSelectedTableSum v agent s)
  have hsum := sparseRatBits_spernerSelectedTableSum_le_inputBits
    v agent s
  omega


/-- The affine weight slope `1-n*rho` has short canonical encoding. -/
theorem sparseRatBits_membershipWeightSlope_le (n : ℕ) (rho : ℚ) :
    sparseRatBits (1 - (n : ℚ) * rho) ≤
      8 + 2 * Nat.size n + 2 * sparseRatBits rho := by
  have hn : sparseRatBits (n : ℚ) ≤ Nat.size n + 1 := by
    simp [sparseRatBits]
  have hneg (q : ℚ) : sparseRatBits (-q) = sparseRatBits q := by
    simp [sparseRatBits]
  have hmul := sparseRatMul_bits (n : ℚ) rho
  have hadd := sparseRatAdd_bits 1 (-((n : ℚ) * rho))
  rw [hneg] at hadd
  have hone : sparseRatBits (1 : ℚ) = 2 := by norm_num [sparseRatBits]
  rw [hone] at hadd
  rw [sub_eq_add_neg]
  omega

end FairDivision.FE
