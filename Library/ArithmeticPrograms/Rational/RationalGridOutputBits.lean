import ArithmeticPrograms.Rational.ComputableRationalGridPerturbation
import ArithmeticPrograms.WordPrograms.BinarySizeBounds

/-!
# Bit size of an affine rational grid entry

The executable perturbation scan selects entries of the form
`v + η * t / Q`, with `1 ≤ t ≤ Q`.  This module bounds the canonical
numerator and denominator of such an entry.  It is an output-size lemma,
not a bit-operation bound for CompPoly specialization or zero testing.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The numerator of a common, possibly unreduced representation. -/
def affineGridRawNum (v η : ℚ) (Q t : ℕ) : ℤ :=
  v.num * (η.den : ℤ) * Q + η.num * t * v.den

/-- The positive denominator of the same representation. -/
def affineGridRawDen (v η : ℚ) (Q : ℕ) : ℕ :=
  v.den * η.den * Q

/-- The canonical numerator and denominator cannot be larger than those of
any positive-denominator integer fraction representing the same rational. -/
theorem rational_num_den_size_le_raw (q : ℚ) (N : ℤ) (D : ℕ)
    (hD : 0 < D) (hq : q = (N : ℚ) / D) :
    Nat.size q.num.natAbs + Nat.size q.den ≤
      Nat.size N.natAbs + Nat.size D := by
  have hq' : q = Rat.divInt N (D : ℤ) := by
    rw [Rat.divInt_eq_div]
    simpa using hq
  have hDInt : (D : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hD)
  obtain ⟨c, hN, hDrep⟩ := Rat.num_den_mk hDInt hq'
  have hc : 0 < c := by
    have hpos : (0 : ℤ) < c * (q.den : ℤ) := by
      rw [← hDrep]
      exact_mod_cast hD
    have hqden : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
    nlinarith
  have hcInt : (1 : ℤ) ≤ c := by omega
  have hc1 : 1 ≤ c.natAbs := by
    have h : (1 : ℤ) ≤ (c.natAbs : ℤ) := by
      simpa [Int.natAbs_of_nonneg hc.le] using hcInt
    exact_mod_cast h
  have hNbound : q.num.natAbs ≤ N.natAbs := by
    rw [hN, Int.natAbs_mul]
    simpa using Nat.mul_le_mul_right q.num.natAbs hc1
  have hDbound : q.den ≤ D := by
    have hqden : (0 : ℤ) ≤ q.den := by exact_mod_cast q.den_pos.le
    have hbound : (q.den : ℤ) ≤ (D : ℤ) := by
      calc
        (q.den : ℤ) = 1 * q.den := by ring
        _ ≤ c * q.den := mul_le_mul_of_nonneg_right hcInt hqden
        _ = D := hDrep.symm
    exact_mod_cast hbound
  exact Nat.add_le_add (Nat.size_le_size hNbound)
    (Nat.size_le_size hDbound)

/-- An affine grid value has an explicit unreduced integer fraction. -/
theorem affineGrid_eq_raw (v η : ℚ) (Q t : ℕ) (hQ : 0 < Q) :
    v + η * (t : ℚ) / Q =
      ((affineGridRawNum v η Q t : ℤ) : ℚ) /
        (affineGridRawDen v η Q : ℚ) := by
  have hv : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have hη : (η.den : ℚ) ≠ 0 := by exact_mod_cast η.den_ne_zero
  have hQr : (Q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQ)
  conv_lhs =>
    rw [← Rat.num_div_den v, ← Rat.num_div_den η]
  unfold affineGridRawNum affineGridRawDen
  push_cast
  field_simp [hv, hη, hQr]

/-- A single affine grid choice has a canonical binary component length
bounded by its explicit, unreduced integer fraction. -/
theorem affineGrid_componentBits_le_raw (v η : ℚ) (Q t : ℕ)
    (hQ : 0 < Q) :
    let w := v + η * (t : ℚ) / Q
    Nat.size w.num.natAbs + Nat.size w.den ≤
      Nat.size (affineGridRawNum v η Q t).natAbs +
        Nat.size (affineGridRawDen v η Q) := by
  have hD : 0 < affineGridRawDen v η Q := by
    unfold affineGridRawDen
    exact Nat.mul_pos (Nat.mul_pos v.den_pos η.den_pos) hQ
  exact rational_num_den_size_le_raw _ _ _ hD
    (affineGrid_eq_raw v η Q t hQ)

/-- A coarse common bound on the magnitudes of all input components and the
grid length. Its bit length is the complexity parameter below. -/
def affineGridHeight (v η : ℚ) (Q : ℕ) : ℕ :=
  1 + v.num.natAbs + v.den + η.num.natAbs + η.den + Q

/-- The unreduced numerator and denominator have cubic magnitude in the
input components and the grid length. -/
theorem affineGrid_raw_magnitude_le (v η : ℚ) (Q t : ℕ)
    (ht : t ≤ Q) :
    (affineGridRawNum v η Q t).natAbs ≤
        2 * (affineGridHeight v η Q) ^ 3 ∧
      affineGridRawDen v η Q ≤
        (affineGridHeight v η Q) ^ 3 := by
  let B := affineGridHeight v η Q
  have hvnum : v.num.natAbs ≤ B := by dsimp [B, affineGridHeight]; omega
  have hvden : v.den ≤ B := by dsimp [B, affineGridHeight]; omega
  have hηnum : η.num.natAbs ≤ B := by dsimp [B, affineGridHeight]; omega
  have hηden : η.den ≤ B := by dsimp [B, affineGridHeight]; omega
  have hQ : Q ≤ B := by dsimp [B, affineGridHeight]; omega
  have htB : t ≤ B := ht.trans hQ
  have hleft : v.num.natAbs * η.den * Q ≤ B ^ 3 := by
    calc
      v.num.natAbs * η.den * Q ≤ B * B * B := by gcongr
      _ = B ^ 3 := by ring
  have hright : η.num.natAbs * t * v.den ≤ B ^ 3 := by
    calc
      η.num.natAbs * t * v.den ≤ B * B * B := by gcongr
      _ = B ^ 3 := by ring
  have hraw : (affineGridRawNum v η Q t).natAbs ≤
      v.num.natAbs * η.den * Q + η.num.natAbs * t * v.den := by
    unfold affineGridRawNum
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      (Int.natAbs_add_le (v.num * (η.den : ℤ) * Q)
        (η.num * t * v.den))
  constructor
  · calc
      (affineGridRawNum v η Q t).natAbs ≤
          v.num.natAbs * η.den * Q + η.num.natAbs * t * v.den := hraw
      _ ≤ B ^ 3 + B ^ 3 := Nat.add_le_add hleft hright
      _ = 2 * B ^ 3 := by ring
  · unfold affineGridRawDen
    calc
      v.den * η.den * Q ≤ B * B * B := by gcongr
      _ = B ^ 3 := by ring

/-- The actual canonical rational entry uses at most six times the binary
length of the component-height bound, plus four fixed bits. -/
theorem affineGrid_componentBits_le_height (v η : ℚ) (Q t : ℕ)
    (hQ : 0 < Q) (ht : t ≤ Q) :
    let w := v + η * (t : ℚ) / Q
    Nat.size w.num.natAbs + Nat.size w.den ≤
      4 + 6 * Nat.size (affineGridHeight v η Q) := by
  let B := affineGridHeight v η Q
  obtain ⟨hnum, hden⟩ := affineGrid_raw_magnitude_le v η Q t ht
  have hraw := affineGrid_componentBits_le_raw v η Q t hQ
  have hnumsize : Nat.size (affineGridRawNum v η Q t).natAbs ≤
      3 + 3 * Nat.size B := by
    calc
      Nat.size (affineGridRawNum v η Q t).natAbs ≤
          Nat.size (2 * B ^ 3) := Nat.size_le_size hnum
      _ ≤ Nat.size 2 + Nat.size (B ^ 3) := natSize_mul_le _ _
      _ ≤ 3 + 3 * Nat.size B := by
        have hpow := natSize_pow_le B 3
        have htwo : Nat.size 2 = 2 := by decide
        omega
  have hdensize : Nat.size (affineGridRawDen v η Q) ≤
      1 + 3 * Nat.size B := by
    exact (Nat.size_le_size hden).trans (natSize_pow_le B 3)
  change Nat.size (v + η * (t : ℚ) / Q).num.natAbs +
      Nat.size (v + η * (t : ℚ) / Q).den ≤ 4 + 6 * Nat.size B
  omega

/-- Binary length of a sum is bounded by the two lengths and one carry bit. -/
theorem natSize_add_le (a b : ℕ) :
    Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have hpowA :
      2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hpowB :
      2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

/-- The common height has binary length linear in the binary lengths of its
six explicit components. -/
theorem natSize_affineGridHeight_le (v η : ℚ) (Q : ℕ) :
    Nat.size (affineGridHeight v η Q) ≤
      6 + Nat.size v.num.natAbs + Nat.size v.den +
        Nat.size η.num.natAbs + Nat.size η.den + Nat.size Q := by
  unfold affineGridHeight
  have h1 := natSize_add_le 1 v.num.natAbs
  have h2 := natSize_add_le (1 + v.num.natAbs) v.den
  have h3 := natSize_add_le (1 + v.num.natAbs + v.den) η.num.natAbs
  have h4 := natSize_add_le
    (1 + v.num.natAbs + v.den + η.num.natAbs) η.den
  have h5 := natSize_add_le
    (1 + v.num.natAbs + v.den + η.num.natAbs + η.den) Q
  norm_num at h1
  omega

/-- The selected entry has a concrete polynomial input-length bound. -/
theorem affineGrid_componentBits_le_input (v η : ℚ) (Q t : ℕ)
    (hQ : 0 < Q) (ht : t ≤ Q) :
    let w := v + η * (t : ℚ) / Q
    Nat.size w.num.natAbs + Nat.size w.den ≤
      40 + 6 * (Nat.size v.num.natAbs + Nat.size v.den +
        Nat.size η.num.natAbs + Nat.size η.den + Nat.size Q) := by
  have hheight := natSize_affineGridHeight_le v η Q
  have hentry := affineGrid_componentBits_le_height v η Q t hQ ht
  dsimp at hentry ⊢
  omega

/-- The same bound for any value actually in a coordinate grid. -/
theorem nearbyRationalGrid_componentBits_le_raw {n : ℕ}
    (v : Fin n → ℚ) (η : ℚ) (Q : ℕ) (hQ : 0 < Q)
    (k : Fin n) (w : ℚ) (hw : w ∈ nearbyRationalGrid v η Q k) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Q ∧
      Nat.size w.num.natAbs + Nat.size w.den ≤
        Nat.size (affineGridRawNum (v k) η Q t).natAbs +
          Nat.size (affineGridRawDen (v k) η Q) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  unfold positiveIntegerGrid at hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hjQ : j < Q := Finset.mem_range.mp hj
  refine ⟨j + 1, by omega, by omega, ?_⟩
  exact affineGrid_componentBits_le_raw (v k) η Q (j + 1) hQ

/-- Every value selected from the finite nearby grid has a binary-size bound
depending only on the input entry, radius, and grid length. -/
theorem nearbyRationalGrid_componentBits_le_height {n : ℕ}
    (v : Fin n → ℚ) (η : ℚ) (Q : ℕ) (hQ : 0 < Q)
    (k : Fin n) (w : ℚ) (hw : w ∈ nearbyRationalGrid v η Q k) :
    Nat.size w.num.natAbs + Nat.size w.den ≤
      4 + 6 * Nat.size (affineGridHeight (v k) η Q) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  unfold positiveIntegerGrid at hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hjQ : j < Q := Finset.mem_range.mp hj
  exact affineGrid_componentBits_le_height (v k) η Q (j + 1)
    hQ (Nat.succ_le_of_lt hjQ)

/-- The grid-entry bound expanded into the input numerator, denominator,
radius, and grid-length bit lengths. -/
theorem nearbyRationalGrid_componentBits_le_input {n : ℕ}
    (v : Fin n → ℚ) (η : ℚ) (Q : ℕ) (hQ : 0 < Q)
    (k : Fin n) (w : ℚ) (hw : w ∈ nearbyRationalGrid v η Q k) :
    Nat.size w.num.natAbs + Nat.size w.den ≤
      40 + 6 * (Nat.size (v k).num.natAbs + Nat.size (v k).den +
        Nat.size η.num.natAbs + Nat.size η.den + Nat.size Q) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  unfold positiveIntegerGrid at hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hjQ : j < Q := Finset.mem_range.mp hj
  exact affineGrid_componentBits_le_input (v k) η Q (j + 1)
    hQ (Nat.succ_le_of_lt hjQ)

/-- The executable sparse scanner's returned valuation coordinates have
bounded canonical binary size. This uses the same nonzero-family and degree
hypotheses as the scanner's correctness theorem; it does not count the bit
operations performed during the scan. -/
theorem sparseNearbyRationalGridScan_outputBits {n : ℕ} {ι : Type*}
    [DecidableEq ι] (I : List ι)
    (P : ι → CPoly.CMvPolynomial n ℚ)
    (hP : ∀ j ∈ I, CPoly.fromCMvPolynomial (P j) ≠ 0)
    (v : Fin n → ℚ) (η : ℚ) (hη : 0 < η)
    (d : ℕ)
    (hdeg : ∀ j ∈ I, ∀ k,
      (CPoly.fromCMvPolynomial (P j)).degreeOf k ≤ d) :
    ∃ w : Fin n → ℚ,
      (sparseNearbyRationalGridScan I P v η d).2 = some w ∧
      ∀ k, Nat.size (w k).num.natAbs + Nat.size (w k).den ≤
        40 + 6 * (Nat.size (v k).num.natAbs + Nat.size (v k).den +
          Nat.size η.num.natAbs + Nat.size η.den +
          Nat.size (d * I.length + 1)) := by
  let Q : ℕ := d * I.length + 1
  have hQ : 0 < Q := by simp [Q]
  have hsize : ∀ k : Fin n,
      d * I.length < (nearbyRationalGrid v η Q k).card := by
    intro k
    rw [nearbyRationalGrid_card v η hη Q hQ k]
    exact Nat.lt_succ_self _
  obtain ⟨w, hwScan, hwGrid, _⟩ :=
    sparseFamilyCoordinatewiseScan_success n I P hP d hdeg
      (nearbyRationalGrid v η Q) hsize
  refine ⟨w, ?_, ?_⟩
  · simpa [sparseNearbyRationalGridScan, Q] using hwScan
  · intro k
    exact nearbyRationalGrid_componentBits_le_input v η Q hQ k
      (w k) (hwGrid k)

/-- Aggregate canonical numerator-and-denominator binary lengths of a
rational vector. -/
def rationalVectorComponentBits {n : ℕ} (v : Fin n → ℚ) : ℕ :=
  ∑ k : Fin n, (Nat.size (v k).num.natAbs + Nat.size (v k).den)

/-- The entire table returned by the sparse scan has an explicit aggregate
output-size bound. The sum has exactly n terms and each term is linear in
the input entry and radius bit lengths and in the grid-length bit count. -/
theorem sparseNearbyRationalGridScan_totalOutputBits {n : ℕ} {ι : Type*}
    [DecidableEq ι] (I : List ι)
    (P : ι → CPoly.CMvPolynomial n ℚ)
    (hP : ∀ j ∈ I, CPoly.fromCMvPolynomial (P j) ≠ 0)
    (v : Fin n → ℚ) (η : ℚ) (hη : 0 < η)
    (d : ℕ)
    (hdeg : ∀ j ∈ I, ∀ k,
      (CPoly.fromCMvPolynomial (P j)).degreeOf k ≤ d) :
    ∃ w : Fin n → ℚ,
      (sparseNearbyRationalGridScan I P v η d).2 = some w ∧
      rationalVectorComponentBits w ≤
        ∑ k : Fin n,
          (40 + 6 * (Nat.size (v k).num.natAbs +
            Nat.size (v k).den + Nat.size η.num.natAbs +
            Nat.size η.den + Nat.size (d * I.length + 1))) := by
  obtain ⟨w, hwScan, hwBits⟩ :=
    sparseNearbyRationalGridScan_outputBits I P hP v η hη d hdeg
  refine ⟨w, hwScan, ?_⟩
  unfold rationalVectorComponentBits
  exact Finset.sum_le_sum (fun k _ => hwBits k)

end FairDivision.FE
