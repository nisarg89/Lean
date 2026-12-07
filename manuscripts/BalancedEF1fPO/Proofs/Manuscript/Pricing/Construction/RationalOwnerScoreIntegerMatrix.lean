import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreIntegerized

/-!
# Integer coefficient matrix for the compact owner-score test

After the manuscript's common-denominator scaling, every owner-score
inequality has integer coefficients. This explicit matrix separates the
finite combinatorics from later determinant-height and bit-cost estimates.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Integer coefficients before the cast into the rational weak-system
scanner. There are only unit coefficients and one- or two-value entries. -/
def ownerScoreIntegerCoeff {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (A : Allocation n m) :
    OwnerScoreProgramRow n m → (Fin n ⊕ Fin n) → ℤ
  | .inl i, .inl j => if j = i then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl (i, g)), .inl j =>
      (if j = A g then v (A g) g else 0) -
        (if j = i then v i g else 0)
  | .inr (.inl (i, g)), .inr j =>
      (if j = i then 1 else 0) - (if j = A g then 1 else 0)
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr i), .inr j =>
      if j = i then (if ownerScoreShortRow A i then -1 else 1) else 0

/-- The rational owner-score program on an integer table is literally the
cast of the explicit integer matrix. -/
theorem ownerScoreIntegerCoeff_cast {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (A : Allocation n m)
    (row : OwnerScoreProgramRow n m) (col : Fin n ⊕ Fin n) :
    (ownerScoreIntegerCoeff v A row col : ℚ) =
      ownerScoreProgramCoeff (fun i g => (v i g : ℚ)) A row col := by
  rcases row with i | ⟨i, g⟩ | i
  · rcases col with j | j
    · simp [ownerScoreIntegerCoeff, ownerScoreProgramCoeff,
        ownerPositiveCoeff]
    · simp [ownerScoreIntegerCoeff, ownerScoreProgramCoeff,
        ownerPositiveCoeff]
  · rcases col with j | j
    · simp [ownerScoreIntegerCoeff, ownerScoreProgramCoeff,
        ownerScoreCoeff]
    · simp [ownerScoreIntegerCoeff, ownerScoreProgramCoeff,
        ownerScoreCoeff]
  · rcases col with j | j
    · simp [ownerScoreIntegerCoeff, ownerScoreProgramCoeff]
    · simp [ownerScoreIntegerCoeff, ownerScoreProgramCoeff]


/-- Every integer owner-score coefficient is bounded by twice a uniform
value bound, plus two unit bits. -/
theorem ownerScoreIntegerCoeff_natAbs_le {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (A : Allocation n m)
    (B : ℕ) (hB : ∀ i g, (v i g).natAbs ≤ B)
    (row : OwnerScoreProgramRow n m) (col : Fin n ⊕ Fin n) :
    (ownerScoreIntegerCoeff v A row col).natAbs ≤ 2 * (B + 1) := by
  rcases row with i | ⟨i, g⟩ | i
  · rcases col with j | j
    · by_cases h : j = i <;> simp [ownerScoreIntegerCoeff, h] <;> omega
    · simp [ownerScoreIntegerCoeff]
  · rcases col with j | j
    · let x : ℤ := if j = A g then v (A g) g else 0
      let y : ℤ := if j = i then v i g else 0
      have hx : x.natAbs ≤ B := by
        by_cases h : j = A g <;> simp [x, h, hB]
      have hy : y.natAbs ≤ B := by
        by_cases h : j = i <;> simp [y, h, hB]
      change (x - y).natAbs ≤ 2 * (B + 1)
      have hxy := Int.natAbs_sub_le x y
      omega
    · by_cases hi : j = i <;> by_cases ha : j = A g <;>
        simp [ownerScoreIntegerCoeff, hi, ha] <;> omega
  · rcases col with j | j
    · simp [ownerScoreIntegerCoeff]
    · by_cases hi : j = i <;>
        by_cases hs : ownerScoreShortRow A i = true <;>
        simp [ownerScoreIntegerCoeff, hi, hs] <;> omega


/-- The explicit owner-score matrix for a rational input, after the usual
integerization, has coefficient magnitude linear in the cleared-value bound. -/
theorem ownerScoreIntegerizedCoeff_natAbs_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (row : OwnerScoreProgramRow n m) (col : Fin n ⊕ Fin n) :
    (ownerScoreIntegerCoeff (rationalTableNum v) A row col).natAbs ≤
      2 * (rationalTableValueBound v + 1) := by
  apply ownerScoreIntegerCoeff_natAbs_le
    (rationalTableNum v) A (rationalTableValueBound v)
  intro i g
  have h := rationalTableNum_abs_le_bound v i g
  have h' : (((rationalTableNum v i g).natAbs : ℕ) : ℤ) ≤
      (rationalTableValueBound v : ℤ) := by
    simpa only [Int.natCast_natAbs] using h
  exact_mod_cast h'

/-- A corresponding binary-length bound for every integerized coefficient. -/
theorem ownerScoreIntegerizedCoeff_bits_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (row : OwnerScoreProgramRow n m) (col : Fin n ⊕ Fin n) :
    Nat.size (ownerScoreIntegerCoeff (rationalTableNum v) A row col).natAbs ≤
      Nat.size (2 * (rationalTableValueBound v + 1)) :=
  Nat.size_le_size (ownerScoreIntegerizedCoeff_natAbs_le v A row col)

end FairDivision.FE
