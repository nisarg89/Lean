import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentValuationWordData
import ArithmeticPrograms.Rational.RationalTableInputSize
import Lax109476Proofs.EncodingSize
import Lax759944Proofs.Encoding
import ArithmeticPrograms.Rational.RationalTableBitstream
import Lax109476Proofs.RamEncodedSize
import Mathlib.Tactic
import Lax109476Proofs.WordDecoding

/-!
# Original rational table size inside the grouped valuation words

Each numerator magnitude and denominator is a separate binary-encoded
word. The canonical grouped tape therefore has at least the usual
entrywise rational bit size, as well as one word per coordinate. This
is the input-size bridge for the preprocessor's quadratic RAM cost.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax759944.BinaryWordEncoding

private theorem fixedAgentBitSize_map_nat
    {α : Type*} (xs : List α) (f : α → ℕ) :
    bitSize (xs.map f) =
      (xs.map (fun x => Nat.size (f x) + 1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, List.map_cons,
        Lax109476Proofs.EncodingSize.bitSize_cons,
        List.sum_cons, ih]

/-- The flat rational table's entrywise bit measure equals the finite
sum over the row-major coordinate list. -/
theorem fixedAgentFlatInputBits_eq_sum
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    rationalTableInputBits v =
      ∑ t : Fin (n * m),
        (Nat.size (fixedAgentFlatRationalValues v t).num.natAbs +
          Nat.size (fixedAgentFlatRationalValues v t).den) := by
  classical
  unfold rationalTableInputBits
  exact (Fintype.sum_equiv finProdFinEquiv.symm
    (fun t : Fin (n * m) =>
      Nat.size (fixedAgentFlatRationalValues v t).num.natAbs +
        Nat.size (fixedAgentFlatRationalValues v t).den)
    (fun p : Fin n × Fin m =>
      Nat.size (v p.1 p.2).num.natAbs +
        Nat.size (v p.1 p.2).den)
    (by intro t; rfl)).symm

/-- The finite-alphabet size of the ordinary valuation words covers
all original rational numerator and denominator bits. -/
theorem rationalTableInputBits_le_fixedAgentValuationWords
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    rationalTableInputBits v ≤
      bitSize (fixedAgentValuationWordTape v) := by
  rw [fixedAgentFlatInputBits_eq_sum]
  -- Rewrite mapped-word sizes before converting the maps to `ofFn`.
  simp only [fixedAgentValuationWordTape,
    Lax109476Proofs.EncodingSize.bitSize_append, fixedAgentBitSize_map_nat]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    Finset.sum_add_distrib]
  omega

/-- Every coordinate contributes at least one word separator. -/
theorem fixedAgentValuation_coordinates_le_bits
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    n * m ≤ bitSize (fixedAgentValuationWordTape v) := by
  have h := Lax759944Proofs.Encoding.length_le_bitSize
    (fixedAgentValuationWordTape v)
  rw [fixedAgentValuationWordTape_length] at h
  omega

open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
open Lax109476Proofs.EncodingSize

/-- The physical row encoding includes all entrywise numerator and
denominator bits. -/
theorem rationalTableInputBits_le_encodeRows_bitSize
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    rationalTableInputBits v ≤ bitSize (encodeRows v) := by
  have hRows : bitSize (encodeRows v) =
      ∑ i : Fin n, ∑ g : Fin m,
        bitSize (encodeRational (v i g)) := by
    simp only [encodeRows, List.flatten_eq_flatMap,
      bitSize_flatMap, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, id_eq, vector_size]
  rw [hRows]
  simp only [rationalTableInputBits, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro g _
  exact (rational_size_bounds (v i g)).2

open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding

private theorem candidate_frame_bitSize_append (xs ys : List ℕ) :
    bitSize (xs ++ ys) = bitSize xs + bitSize ys := by
  simp [bitSize, encode, List.flatMap_append]

/-- A fixed-length vector of rational encodings inherits an
entrywise bit cap. -/
theorem encodeVector_bitSize_le_entryCap
    {d : ℕ} (x : Fin d → ℚ) (K : ℕ)
    (hx : ∀ i, bitSize (encodeRational (x i)) ≤ K) :
    bitSize (encodeVector x) ≤ d * K := by
  induction d with
  | zero => simp [encodeVector, bitSize, encode]
  | succ d ih =>
      rw [← Fin.cons_self_tail x,
        encodeVector_cons, candidate_frame_bitSize_append]
      have hhead := hx 0
      have htail : ∀ j : Fin d,
          bitSize (encodeRational ((Fin.tail x) j)) ≤ K := by
        intro j
        simpa only [Fin.tail] using hx j.succ
      have hrest := ih (Fin.tail x) htail
      calc
        bitSize (encodeRational (x 0)) +
            bitSize (encodeVector (Fin.tail x)) ≤
            K + d * K := Nat.add_le_add hhead hrest
        _ = (d + 1) * K := by ring

/-- The same statement for a row-major table. -/
theorem encodeRows_bitSize_le_entryCap
    {r c : ℕ} (x : Fin r → Fin c → ℚ) (K : ℕ)
    (hx : ∀ i j,
      bitSize (encodeRational (x i j)) ≤ K) :
    bitSize (encodeRows x) ≤ r * c * K := by
  induction r with
  | zero => simp [encodeRows, bitSize, encode]
  | succ r ih =>
      rw [← Fin.cons_self_tail x,
        encodeRows_cons, candidate_frame_bitSize_append]
      have hhead := encodeVector_bitSize_le_entryCap
        (x 0) K (hx 0)
      have htail : ∀ i : Fin r, ∀ j : Fin c,
          bitSize (encodeRational ((Fin.tail x) i j)) ≤ K := by
        intro i j
        simpa only [Fin.tail] using hx i.succ j
      have hrest := ih (Fin.tail x) htail
      calc
        bitSize (encodeVector (x 0)) +
            bitSize (encodeRows (Fin.tail x)) ≤
            c * K + r * c * K :=
          Nat.add_le_add hhead hrest
        _ = (r + 1) * c * K := by ring

/-- The exact Lax row encoding of the original valuation table uses
quadratically many bits in the ordinary instance bit length. -/
theorem ordinaryValuationEncodeRows_bitSize_le
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    bitSize (encodeRows v) ≤
      (n * m) * (4 + 2 * rationalTableInputBits v) := by
  let S := rationalTableInputBits v
  have hEntry (i : Fin n) (g : Fin m) :
      Nat.size (v i g).num.natAbs +
        Nat.size (v i g).den ≤ S := by
    unfold S rationalTableInputBits
    have h := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n × Fin m)))
      (f := fun p : Fin n × Fin m =>
        Nat.size (v p.1 p.2).num.natAbs +
          Nat.size (v p.1 p.2).den)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (i, g))
    simpa using h
  have hRational (i : Fin n) (g : Fin m) :
      bitSize (encodeRational (v i g)) ≤ 4 + 2 * S := by
    rw [Lax109476Proofs.RamEncodedSize.rational_bits]
    have hSign := Lax109476Proofs.RamRationalArrays.rationalSign_le_one
      (v i g)
    have hSignSize := Nat.size_le_size hSign
    norm_num at hSignSize
    have hEntryBound := hEntry i g
    omega
  exact encodeRows_bitSize_le_entryCap v (4 + 2 * S) hRational

/-- Replacing table size and item count by the ordinary file length
gives a simple quadratic table-encoding cap. -/
theorem ordinaryValuationEncodeRows_bitSize_input
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    bitSize (encodeRows v) ≤
      (rationalInstanceBits v).length *
        (4 + 2 * (rationalInstanceBits v).length) := by
  have hRows := ordinaryValuationEncodeRows_bitSize_le v
  have hEntries : n * m ≤ (rationalInstanceBits v).length := by
    have hCard := tableEntryCost_card_le v
    have hCost : tableEntryCost rationalEntryBitCost v ≤
        rationalInstanceBitCost v := by
      simp [rationalInstanceBitCost]
    exact hCard.trans
      (hCost.trans (rationalInstanceBitCost_le_bits_length v))
  have hSource := rationalTableInputBits_le_instanceBits_length v
  exact hRows.trans (Nat.mul_le_mul hEntries (by omega))


end FairDivision.FE
