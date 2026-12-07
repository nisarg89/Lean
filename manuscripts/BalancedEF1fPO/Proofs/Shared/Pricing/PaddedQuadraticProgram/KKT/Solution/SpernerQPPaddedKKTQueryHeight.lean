import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import Lax109476Proofs.EncodingSize
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Rational height implied by the actual binary FE query tape

Every rational field in a canonical FE padded-KKT query has numerator
and denominator bounded by `2^L`, where `L` is any cap on the binary
query length. This is the bridge from an abstract common-height premise
in the LP writer to a bound measured in the runtime input itself.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.EncodingSize
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.WordDecoding

theorem rational_height_of_encoding_bits (q : ℚ) (L : ℕ)
    (h : bitSize (encodeRational q) ≤ L) : Height q (2 ^ L) := by
  have hsmall := (rational_size_bounds q).2
  have hnum : Nat.size q.num.natAbs ≤ L := by omega
  have hden : Nat.size q.den ≤ L := by omega
  constructor
  · exact (Nat.lt_size_self q.num.natAbs).le.trans
      (Nat.pow_le_pow_right (by decide) hnum)
  · exact (Nat.lt_size_self q.den).le.trans
      (Nat.pow_le_pow_right (by decide) hden)

theorem vector_height_of_encoding_bits {n : ℕ}
    (x : Fin n → ℚ) (L : ℕ)
    (h : bitSize (encodeVector x) ≤ L) :
    ∀ i, Height (x i) (2 ^ L) := by
  intro i
  rw [vector_size] at h
  have hi : bitSize (encodeRational (x i)) ≤
      ∑ j : Fin n, bitSize (encodeRational (x j)) :=
    Finset.single_le_sum
      (fun j _ => Nat.zero_le (bitSize (encodeRational (x j))))
      (Finset.mem_univ i)
  exact rational_height_of_encoding_bits (x i) L (hi.trans h)

theorem rows_height_of_encoding_bits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (L : ℕ)
    (h : bitSize (encodeRows v) ≤ L) :
    ∀ i g, Height (v i g) (2 ^ L) := by
  intro i g
  have hrows : bitSize (encodeRows v) =
      ∑ j : Fin n, bitSize (encodeVector (v j)) := by
    simp only [encodeRows, List.flatten_eq_flatMap,
      bitSize_flatMap, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hrows] at h
  have hi : bitSize (encodeVector (v i)) ≤
      ∑ j : Fin n, bitSize (encodeVector (v j)) :=
    Finset.single_le_sum
      (fun j _ => Nat.zero_le (bitSize (encodeVector (v j))))
      (Finset.mem_univ i)
  exact vector_height_of_encoding_bits (v i) L (hi.trans h) g

/-- Every query rational satisfies one common input-length height bound. -/
theorem SpernerQPPaddedKKTQuery.height_of_bitSize
    (q : SpernerQPPaddedKKTQuery) (L : ℕ)
    (h : bitSize q.encode ≤ L) :
    (∀ i g, Height (q.v i g) (2 ^ L)) ∧
    Height q.rho (2 ^ L) ∧ Height q.M₀ (2 ^ L) ∧
    Height q.lam (2 ^ L) ∧
    (∀ i, Height (q.w i) (2 ^ L)) ∧
    (∀ i, Height (q.x.xi i) (2 ^ L)) ∧
    (∀ g, Height (q.x.price g) (2 ^ L)) ∧
    (∀ i, Height (q.x.positiveXi i) (2 ^ L)) := by
  have hparts :
      bitSize (encodeRows q.v) ≤ L ∧
      bitSize (encodeRational q.rho) ≤ L ∧
      bitSize (encodeRational q.M₀) ≤ L ∧
      bitSize (encodeRational q.lam) ≤ L ∧
      bitSize (encodeVector q.w) ≤ L ∧
      bitSize (encodeVector q.x.xi) ≤ L ∧
      bitSize (encodeVector q.x.price) ≤ L ∧
      bitSize (encodeVector q.x.positiveXi) ≤ L := by
    simp only [SpernerQPPaddedKKTQuery.encode,
      SpernerQPPaddedKKTQuery.payload,
      bitSize_append, bitSize_cons, bitSize_nil] at h
    omega
  rcases hparts with ⟨hv, hrho, hM₀, hlam, hw, hxi, hprice, hpositive⟩
  exact ⟨rows_height_of_encoding_bits q.v L hv,
    rational_height_of_encoding_bits q.rho L hrho,
    rational_height_of_encoding_bits q.M₀ L hM₀,
    rational_height_of_encoding_bits q.lam L hlam,
    vector_height_of_encoding_bits q.w L hw,
    vector_height_of_encoding_bits q.x.xi L hxi,
    vector_height_of_encoding_bits q.x.price L hprice,
    vector_height_of_encoding_bits q.x.positiveXi L hpositive⟩

theorem vector_dimension_le_encoding_bits {n : ℕ}
    (x : Fin n → ℚ) : n ≤ bitSize (encodeVector x) := by
  rw [vector_size]
  calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, bitSize (encodeRational (x i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (rational_size_bounds (x i)).1
      omega

theorem SpernerQPPaddedKKTQuery.dimensions_le_bitSize
    (q : SpernerQPPaddedKKTQuery) :
    q.n ≤ bitSize q.encode ∧ q.m ≤ bitSize q.encode := by
  have hn := vector_dimension_le_encoding_bits q.w
  have hm := vector_dimension_le_encoding_bits q.x.price
  have hparts :
      bitSize (encodeVector q.w) ≤ bitSize q.encode ∧
      bitSize (encodeVector q.x.price) ≤ bitSize q.encode := by
    simp only [SpernerQPPaddedKKTQuery.encode,
      SpernerQPPaddedKKTQuery.payload,
      bitSize_append, bitSize_cons, bitSize_nil]
    omega
  exact ⟨hn.trans hparts.1, hm.trans hparts.2⟩

end FairDivision.FE
