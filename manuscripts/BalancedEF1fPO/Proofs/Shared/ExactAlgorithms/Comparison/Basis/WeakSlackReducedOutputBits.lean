import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedBits
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakSlackReducedCramer

/-!
# Output size of a reduced integer Cramer coordinate

This is the next arithmetic ingredient for a fixed-agent bit-runtime theorem.
It bounds the canonical rational numerator and denominator of one Cramer
coordinate after the reduced matrix and right-hand side have been cleared to
integers. It does not count the operations used to evaluate determinants.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Cancellation in a rational quotient can only decrease the numerator and
denominator magnitudes of its signed integer representation. -/
theorem rational_integer_ratio_bits_le (N D : ℤ) (hD : D ≠ 0) :
    let q : ℚ := (N : ℚ) / (D : ℚ)
    Nat.size q.num.natAbs + Nat.size q.den ≤
      Nat.size N.natAbs + Nat.size D.natAbs := by
  let q : ℚ := (N : ℚ) / (D : ℚ)
  have hq : q = Rat.divInt N D := by
    rw [Rat.divInt_eq_div]
  obtain ⟨a, hN, hDrep⟩ := Rat.num_den_mk hD hq
  have ha : a ≠ 0 := by
    intro ha0
    apply hD
    simpa [ha0] using hDrep
  have ha1 : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr ha)
  have hNbound : q.num.natAbs ≤ N.natAbs := by
    calc
      q.num.natAbs = 1 * q.num.natAbs := by omega
      _ ≤ a.natAbs * q.num.natAbs := Nat.mul_le_mul_right _ ha1
      _ = N.natAbs := by rw [hN, Int.natAbs_mul]
  have hDbound : q.den ≤ D.natAbs := by
    calc
      q.den = 1 * q.den := by omega
      _ ≤ a.natAbs * q.den := Nat.mul_le_mul_right _ ha1
      _ = D.natAbs := by rw [hDrep, Int.natAbs_mul]; simp
  exact Nat.add_le_add (Nat.size_le_size hNbound)
    (Nat.size_le_size hDbound)

/-- A Cramer coordinate of a bounded integer square system has short
canonical rational numerator and denominator. The determinant order is
bounded by `2c`; the bound is independent of the number of weak rows. -/
theorem reducedIntegerCramer_coordinate_bits_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℤ) (b : I → ℤ) (i : I) (c B : ℕ)
    (hcard : Fintype.card I ≤ c + c)
    (hentry : ∀ u v, |C u v| ≤ (B : ℤ))
    (hb : ∀ u, |b u| ≤ (B : ℤ))
    (hdet : C.det ≠ 0) :
    let q : ℚ := ((C.updateCol i b).det : ℚ) / (C.det : ℚ)
    Nat.size q.num.natAbs + Nat.size q.den ≤
      2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  let q : ℚ := ((C.updateCol i b).det : ℚ) / (C.det : ℚ)
  have hreplace : ∀ u v, |(C.updateCol i b) u v| ≤ (B : ℤ) := by
    intro u v
    by_cases hvi : v = i
    · simpa [Matrix.updateCol_apply, hvi] using hb u
    · simpa [Matrix.updateCol_apply, hvi] using hentry u v
  have hnum := reducedWeakSlack_integerDet_bits_le
    (C.updateCol i b) c B hcard hreplace
  have hden := reducedWeakSlack_integerDet_bits_le
    C c B hcard hentry
  have hraw := rational_integer_ratio_bits_le
    (C.updateCol i b).det C.det hdet
  change Nat.size q.num.natAbs + Nat.size q.den ≤
    2 * (2 + (c + c) * ((c + c) + Nat.size B))
  calc
    Nat.size q.num.natAbs + Nat.size q.den ≤
        Nat.size (C.updateCol i b).det.natAbs +
          Nat.size C.det.natAbs := hraw
    _ ≤ (2 + (c + c) * ((c + c) + Nat.size B)) +
        (2 + (c + c) * ((c + c) + Nat.size B)) :=
      Nat.add_le_add hnum hden
    _ = 2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by omega


/-- The executable rational Cramer candidate on an integer-cast matrix is
the quotient of its two integer determinants. -/
theorem finiteRationalCramerCandidate_intCast
    {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℤ) (b : I → ℤ) (i : I) :
    finiteRationalCramerCandidate
      (C.map (fun a : ℤ => (a : ℚ))) (fun j => (b j : ℚ)) i =
      ((C.updateCol i b).det : ℚ) / (C.det : ℚ) := by
  have hupdate :
      (C.map (fun a : ℤ => (a : ℚ))).updateCol i
        (fun j => (b j : ℚ)) =
      (C.updateCol i b).map (fun a : ℤ => (a : ℚ)) := by
    ext u v
    simp [Matrix.updateCol_apply, Matrix.map_apply]
  simp only [finiteRationalCramerCandidate, Matrix.cramer_apply, hupdate]
  rw [← Int.cast_det, ← Int.cast_det]

/-- The executable rational Cramer candidate obeys the reduced integer
coordinate bit bound when its matrix was cleared to integers. -/
theorem finiteRationalCramerCandidate_intCast_bits_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℤ) (b : I → ℤ) (i : I) (c B : ℕ)
    (hcard : Fintype.card I ≤ c + c)
    (hentry : ∀ u v, |C u v| ≤ (B : ℤ))
    (hb : ∀ u, |b u| ≤ (B : ℤ))
    (hdet : C.det ≠ 0) :
    let q := finiteRationalCramerCandidate
      (C.map (fun a : ℤ => (a : ℚ))) (fun j => (b j : ℚ)) i
    Nat.size q.num.natAbs + Nat.size q.den ≤
      2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  rw [finiteRationalCramerCandidate_intCast]
  exact reducedIntegerCramer_coordinate_bits_le C b i c B hcard hentry hb hdet

end FairDivision.FE
