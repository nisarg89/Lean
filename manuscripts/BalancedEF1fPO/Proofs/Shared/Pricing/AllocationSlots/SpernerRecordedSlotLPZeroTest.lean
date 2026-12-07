import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPCode
import Lax109476Proofs.WordDecoding
import Lax109476Proofs.RamTrajectoryBounds
import Mathlib.Tactic

/-!
# A computable LP for one integral self-reduction test

The original maximization program has `R` rows and `E` variables. The
extra first row enforces primal value at least the previously certified
optimum `M`. The remaining `E` rows force selected coordinates to zero;
unselected rows are tautologies. The test program has zero objective,
so its exact Lax certificate answers a feasibility question. The mask
can be updated in one edge-code position without reindexing.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotLPCode

open Lax109476.LinearProgram Lax109476.RationalEncoding
open Lax109476Proofs.RationalArithmeticBounds

/-- A computable `R+E+1`-row LP that tests the optimum face and a set of
zero-coordinate restrictions. The optimum `M` is in Lax's maximization
orientation, so the new row is `-c·x ≤ -M`. -/
def zeroTestProgram {R E : ℕ} (P : Program ℚ R E)
    (M : ℚ) (zeroMask : Fin E → Bool) : Program ℚ (R + (E + 1)) E where
  A i j :=
    Fin.addCases (fun r => P.A r j)
      (Fin.cases (-P.c j)
        (fun e => if zeroMask e then if j = e then 1 else 0 else 0)) i
  b i :=
    Fin.addCases P.b (Fin.cases (-M) (fun _ => 0)) i
  c _ := 0

/-- The exact logical word count of one feasibility test. -/
theorem zeroTestProgram_length {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) (zeroMask : Fin E → Bool) :
    (encodeProgram (zeroTestProgram P M zeroMask)).length =
      2 + 3 * ((R + (E + 1)) * E + (R + (E + 1)) + E) := by
  rw [Lax109476Proofs.WordDecoding.encodeProgram_rows]
  simp only [List.length_cons, List.length_append,
    Lax109476Proofs.WordDecoding.encodeRows_length,
    Lax109476Proofs.WordDecoding.encodeVector_length,
    Nat.mul_assoc]
  omega


/-- A zero test introduces only the first optimum value, unit coefficients,
and zeros. A common original-program height and a height for M therefore
give a common height for the enlarged test program. -/
theorem zeroTestProgram_data_height {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) (zeroMask : Fin E → Bool)
    (B T : ℕ) (hB : 1 ≤ B)
    (hA : ∀ i j, Lax109476Proofs.RationalArithmeticBounds.Height (P.A i j) B)
    (hb : ∀ i, Lax109476Proofs.RationalArithmeticBounds.Height (P.b i) B)
    (hc : ∀ j, Lax109476Proofs.RationalArithmeticBounds.Height (P.c j) B)
    (hM : Lax109476Proofs.RationalArithmeticBounds.Height M T) :
    (∀ i j, Lax109476Proofs.RationalArithmeticBounds.Height
      ((zeroTestProgram P M zeroMask).A i j) (max B T)) ∧
    (∀ i, Lax109476Proofs.RationalArithmeticBounds.Height
      ((zeroTestProgram P M zeroMask).b i) (max B T)) ∧
    ∀ j, Lax109476Proofs.RationalArithmeticBounds.Height
      ((zeroTestProgram P M zeroMask).c j) (max B T) := by
  have hC : 1 ≤ max B T := hB.trans (le_max_left B T)
  have hzero : Height (0 : ℚ) (max B T) :=
    height_mono 0 height_zero hC
  have hone : Height (1 : ℚ) (max B T) :=
    height_nat 1 (max B T) hC hC
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine Fin.addCases (fun r => ?_) (fun k => ?_) i
    · simpa only [zeroTestProgram, Fin.addCases_left] using
        height_mono _ (hA r j) (le_max_left B T)
    · refine Fin.cases ?_ (fun e => ?_) k
      · simpa only [zeroTestProgram, Fin.addCases_right, Fin.cases_zero] using
          height_mono _ (height_neg _ B (hc j)) (le_max_left B T)
      · simp only [zeroTestProgram, Fin.addCases_right, Fin.cases_succ]
        split_ifs <;> first | exact hone | exact hzero
  · intro i
    refine Fin.addCases (fun r => ?_) (fun k => ?_) i
    · simpa only [zeroTestProgram, Fin.addCases_left] using
        height_mono _ (hb r) (le_max_left B T)
    · refine Fin.cases ?_ (fun e => ?_) k
      · simpa only [zeroTestProgram, Fin.addCases_right, Fin.cases_zero] using
          height_mono _ (height_neg _ T hM) (le_max_right B T)
      · simpa only [zeroTestProgram, Fin.addCases_right, Fin.cases_succ] using
          hzero
  · intro j
    simpa only [zeroTestProgram] using hzero

/-- Conditional binary length of every zero-test LP. To make this an FE
polynomial bound, the first solver's returned optimum M still needs an
input-polynomial height bound. -/
theorem zeroTestProgram_bitSize_le_of_height {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) (zeroMask : Fin E → Bool)
    (B T : ℕ) (hB : 1 ≤ B)
    (hA : ∀ i j, Lax109476Proofs.RationalArithmeticBounds.Height (P.A i j) B)
    (hb : ∀ i, Lax109476Proofs.RationalArithmeticBounds.Height (P.b i) B)
    (hc : ∀ j, Lax109476Proofs.RationalArithmeticBounds.Height (P.c j) B)
    (hM : Lax109476Proofs.RationalArithmeticBounds.Height M T) :
    Lax759944.BinaryWordEncoding.bitSize
      (encodeProgram (zeroTestProgram P M zeroMask)) ≤
      (R + (E + 1)) + E + 2 +
        ((R + (E + 1)) * E + (R + (E + 1)) + E) *
          (4 + 2 * (max B T).size) := by
  obtain ⟨hA', hb', hc'⟩ :=
    zeroTestProgram_data_height P M zeroMask B T hB hA hb hc hM
  exact Lax109476Proofs.RecoveryArithmeticBounds.program_height_size
    (zeroTestProgram P M zeroMask) (max B T) hA' hb' hc'


/-- The first optimal certificate's primal coordinates bound the optimum
value's numeric height. Its logarithmic height grows linearly with E. -/
theorem primalValue_height_of_coordinates {R E : ℕ}
    (P : Program ℚ R E) (x : Fin E → ℚ) (B T : ℕ)
    (hc : ∀ j, Height (P.c j) B)
    (hx : ∀ j, Height (x j) T) :
    Height (primalValue P x) ((2 * (B * T)) ^ E) := by
  have hterms : ∀ j ∈ (Finset.univ : Finset (Fin E)),
      Height (P.c j * x j) (B * T) := by
    intro j _
    exact height_mul _ _ B T (hc j) (hx j)
  simpa [primalValue] using
    (height_sum (Finset.univ : Finset (Fin E))
      (fun j => P.c j * x j) (B * T) hterms)


/-- The optimum-height expression above has polynomial bit length in the
edge count and the logarithmic heights of the program and certificate. -/
theorem primalValue_height_size_le (E B T : ℕ) :
    Nat.size ((2 * (B * T)) ^ E) ≤
      E * (2 + Nat.size B + Nat.size T) + 1 := by
  have hpow :=
    Lax109476Proofs.RationalSizeBounds.size_pow_le (2 * (B * T)) E
  have houter :=
    Lax109476Proofs.RationalSizeBounds.size_mul_le 2 (B * T)
  have hinner :=
    Lax109476Proofs.RationalSizeBounds.size_mul_le B T
  have htwo : Nat.size 2 = 2 := by decide
  have houter' : Nat.size (2 * (B * T)) ≤
      2 + Nat.size (B * T) := by simpa only [htwo] using houter
  have hcap : Nat.size (2 * (B * T)) ≤
      2 + Nat.size B + Nat.size T := by omega
  have hmul := Nat.mul_le_mul_left E hcap
  omega

/-- A direct zero-test size bound from the first certificate's primal
coordinate height, without treating the optimum as an opaque input. -/
theorem zeroTestProgram_bitSize_le_of_coordinate_height {R E : ℕ}
    (P : Program ℚ R E) (x : Fin E → ℚ)
    (zeroMask : Fin E → Bool) (B T : ℕ) (hB : 1 ≤ B)
    (hA : ∀ i j, Height (P.A i j) B)
    (hb : ∀ i, Height (P.b i) B)
    (hc : ∀ j, Height (P.c j) B)
    (hx : ∀ j, Height (x j) T) :
    Lax759944.BinaryWordEncoding.bitSize
      (encodeProgram (zeroTestProgram P (primalValue P x) zeroMask)) ≤
      (R + (E + 1)) + E + 2 +
        ((R + (E + 1)) * E + (R + (E + 1)) + E) *
          (4 + 2 * (max B ((2 * (B * T)) ^ E)).size) := by
  exact zeroTestProgram_bitSize_le_of_height
    P (primalValue P x) zeroMask B ((2 * (B * T)) ^ E)
    hB hA hb hc (primalValue_height_of_coordinates P x B T hc hx)


/-- If an optimal LP certificate fits in K encoded bits, every primal
coordinate has numeric height at most 2^K. This uses the actual solver
output, rather than assuming it chose a specially compressed certificate. -/
theorem optimalCertificate_coordinates_height {R E : ℕ}
    (x : Fin E → ℚ) (dual : Fin R → ℚ) (K : ℕ)
    (hcert : Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeCertificate
        (Lax109476.RationalCertificates.Certificate.optimal x dual)) ≤ K) :
    ∀ j, Height (x j) (2 ^ K) := by
  intro j
  have hcoord : Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeRational (x j)) ≤
      Lax759944.BinaryWordEncoding.bitSize
        (Lax109476.RationalEncoding.encodeVector x) := by
    rw [Lax109476Proofs.EncodingSize.vector_size]
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin E)))
      (f := fun k : Fin E =>
        Lax759944.BinaryWordEncoding.bitSize
          (Lax109476.RationalEncoding.encodeRational (x k)))
      (fun k _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hvec : Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeVector x) ≤
      Lax759944.BinaryWordEncoding.bitSize
        (Lax109476.RationalEncoding.encodeCertificate
          (Lax109476.RationalCertificates.Certificate.optimal x dual)) := by
    rw [Lax109476.RationalEncoding.encodeCertificate,
      Lax109476Proofs.EncodingSize.bitSize_append,
      Lax109476Proofs.EncodingSize.bitSize_append]
    omega
  exact Lax109476Proofs.RamTrajectoryBounds.height_of_encoding
    (x j) K ((hcoord.trans hvec).trans hcert)

/-- The optimum value and every subsequent zero-test LP have an explicit
polynomial input-size bound in the size K of the first solver output. -/
theorem zeroTestProgram_bitSize_le_of_certificate_size {R E : ℕ}
    (P : Program ℚ R E) (x : Fin E → ℚ)
    (dual : Fin R → ℚ) (zeroMask : Fin E → Bool)
    (B K : ℕ) (hB : 1 ≤ B)
    (hA : ∀ i j, Height (P.A i j) B)
    (hb : ∀ i, Height (P.b i) B)
    (hc : ∀ j, Height (P.c j) B)
    (hcert : Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeCertificate
        (Lax109476.RationalCertificates.Certificate.optimal x dual)) ≤ K) :
    Lax759944.BinaryWordEncoding.bitSize
      (encodeProgram (zeroTestProgram P (primalValue P x) zeroMask)) ≤
      (R + (E + 1)) + E + 2 +
        ((R + (E + 1)) * E + (R + (E + 1)) + E) *
          (4 + 2 * (Nat.size B +
            E * (3 + Nat.size B + K) + 1)) := by
  let H := (2 * (B * (2 ^ K))) ^ E
  have hx := optimalCertificate_coordinates_height x dual K hcert
  have hraw := zeroTestProgram_bitSize_le_of_coordinate_height
    P x zeroMask B (2 ^ K) hB hA hb hc hx
  have hH : Nat.size H ≤ E * (3 + Nat.size B + K) + 1 := by
    have hh := primalValue_height_size_le E B (2 ^ K)
    rw [Nat.size_pow] at hh
    have hrhs : 2 + Nat.size B + (K + 1) =
        3 + Nat.size B + K := by omega
    rw [hrhs] at hh
    exact hh
  have hmax : Nat.size (max B H) ≤ Nat.size B + Nat.size H := by
    by_cases h : B ≤ H
    · rw [max_eq_right h]
      omega
    · have h' : H ≤ B := Nat.le_of_not_ge h
      rw [max_eq_left h']
      omega
  have hcap : Nat.size (max B H) ≤
      Nat.size B + E * (3 + Nat.size B + K) + 1 := by
    omega
  have hcoeff : 4 + 2 * Nat.size (max B H) ≤
      4 + 2 * (Nat.size B + E * (3 + Nat.size B + K) + 1) := by
    omega
  have hmul := Nat.mul_le_mul_left
    ((R + (E + 1)) * E + (R + (E + 1)) + E) hcoeff
  calc
    _ ≤ (R + (E + 1)) + E + 2 +
        ((R + (E + 1)) * E + (R + (E + 1)) + E) *
          (4 + 2 * Nat.size (max B H)) := by
      simpa only [H] using hraw
    _ ≤ _ := Nat.add_le_add_left hmul _

/-- The mathematical meaning of a feasible zero-test point. -/
def ZeroTestFeasible {R E : ℕ} (P : Program ℚ R E)
    (M : ℚ) (zeroMask : Fin E → Bool) (x : Fin E → ℚ) : Prop :=
  PrimalFeasible P x ∧
    M ≤ primalValue P x ∧
      ∀ j, zeroMask j = true → x j = 0

/-- The test input is feasible exactly when its point lies in the original
optimum face and has the selected coordinates zero. -/
theorem zeroTestProgram_feasible_iff {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) (zeroMask : Fin E → Bool)
    (x : Fin E → ℚ) :
    PrimalFeasible (zeroTestProgram P M zeroMask) x ↔
      ZeroTestFeasible P M zeroMask x := by
  constructor
  · intro hx
    refine ⟨⟨hx.1, ?_⟩, ?_, ?_⟩
    · intro r
      have hr := hx.2 (Fin.castAdd (E + 1) r)
      simpa [rowValue, zeroTestProgram, Fin.addCases_left] using hr
    · have hv := hx.2 (Fin.natAdd R (0 : Fin (E + 1)))
      have hvalue : -primalValue P x ≤ -M := by
        simpa [rowValue, zeroTestProgram, primalValue,
          Finset.sum_neg_distrib, Fin.addCases_right] using hv
      exact neg_le_neg_iff.mp hvalue
    · intro j hj
      have hz := hx.2 (Fin.natAdd R (Fin.succ j))
      have hle : x j ≤ 0 := by
        simpa [rowValue, zeroTestProgram, hj,
          Fin.addCases_right] using hz
      exact le_antisymm hle (hx.1 j)
  · rintro ⟨hP, hM, hzero⟩
    refine ⟨hP.1, ?_⟩
    intro i
    refine Fin.addCases (fun r => ?_) (fun k => ?_) i
    · simpa [rowValue, zeroTestProgram,
        Fin.addCases_left] using hP.2 r
    · refine Fin.cases ?_ (fun j => ?_) k
      · have hv : -primalValue P x ≤ -M := neg_le_neg hM
        simpa [rowValue, zeroTestProgram, primalValue,
          Finset.sum_neg_distrib, Fin.addCases_right] using hv
      · cases hj : zeroMask j with
        | false => simp [rowValue, zeroTestProgram, hj,
            Fin.addCases_right]
        | true =>
            have hz : x j = 0 := hzero j hj
            simpa [rowValue, zeroTestProgram, hj, hz,
              Fin.addCases_right] using (le_refl (0 : ℚ))

end FairDivision.FE.SpernerRecordedSlotLPCode
