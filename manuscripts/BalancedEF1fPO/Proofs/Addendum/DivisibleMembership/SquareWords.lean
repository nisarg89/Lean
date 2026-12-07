import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.StateCoordinates
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Relation
import ArithmeticPrograms.Rational.RationalWordInputsFP
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! Exact physical coefficient and state coordinate reads for the square assignment map. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership.SquareWords

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP Lax109476.RationalEncoding Lax109476Proofs.WordDecoding

def packet {N : ℕ} (v : Fin N → Fin N → ℚ) (δ P : ℚ) (s : Fin (stateDimension N) → ℚ) : Word :=
  pair (pair (List.replicate N true) (pair (rat δ) (rat P)))
    (pair (block (encodeRows v)) (block (encodeVector s)))

def size (z : Word) : ℕ := (pairFst (pairFst z)).length
def floorWord (z : Word) : Word := pairFst (pairSnd (pairFst z))
def priceLimitWord (z : Word) : Word := pairSnd (pairSnd (pairFst z))
def values (z : Word) : Word := pairFst (pairSnd z)
def coordinates (z : Word) : Word := pairSnd (pairSnd z)

theorem size_unary : UnaryFn size := by
  exact UnaryFn.length (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)

theorem fields_fp : floorWord ∈ FP ∧ priceLimitWord ∈ FP ∧ values ∈ FP ∧ coordinates ∈ FP := by
  have first := Cobham.fstBlock_mem_FP
  have second := Cobham.sndBlock_mem_FP
  have params := mem_FP_comp first second
  exact ⟨mem_FP_comp params first, mem_FP_comp params second,
    mem_FP_comp second first, mem_FP_comp second second⟩

@[simp] theorem size_packet {N : ℕ} (v : Fin N → Fin N → ℚ) (δ P : ℚ)
    (s : Fin (stateDimension N) → ℚ) : size (packet v δ P s) = N := by simp [size, packet]

@[simp] theorem floor_packet {N : ℕ} (v : Fin N → Fin N → ℚ) (δ P : ℚ)
    (s : Fin (stateDimension N) → ℚ) : floorWord (packet v δ P s) = rat δ := by simp [floorWord, packet]

@[simp] theorem limit_packet {N : ℕ} (v : Fin N → Fin N → ℚ) (δ P : ℚ)
    (s : Fin (stateDimension N) → ℚ) : priceLimitWord (packet v δ P s) = rat P := by simp [priceLimitWord, packet]

noncomputable def valuationAt (root : Word → Word) (i g : Word → ℕ) : Word → Word :=
  RationalWordInputsFP.readAt (fun z => 3 * (size (root z) * i z + g z)) (values ∘ root)

noncomputable def coordinateAt (root : Word → Word) (j : Word → ℕ) : Word → Word :=
  RationalWordInputsFP.readAt (fun z => 3 * j z) (coordinates ∘ root)

theorem valuationAt_fp {root : Word → Word} {i g : Word → ℕ}
    (hr : root ∈ FP) (hi : UnaryFn i) (hg : UnaryFn g) : valuationAt root i g ∈ FP := by
  exact RationalWordInputsFP.readAt_fp
    ((UnaryFn.const 3).mul (((size_unary.comp hr).mul hi).add hg))
    (mem_FP_comp hr fields_fp.2.2.1)

theorem coordinateAt_fp {root : Word → Word} {j : Word → ℕ}
    (hr : root ∈ FP) (hj : UnaryFn j) : coordinateAt root j ∈ FP := by
  exact RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul hj)
    (mem_FP_comp hr fields_fp.2.2.2)

theorem valuationAt_correct {N : ℕ} (v : Fin N → Fin N → ℚ) (δ P : ℚ)
    (s : Fin (stateDimension N) → ℚ) (z : Word)
    (root : Word → Word) (a b : Word → ℕ) (i g : Fin N) (hr : root z = packet v δ P s)
    (ha : a z = i.val) (hb : b z = g.val) :
    valuationAt root a b z = rat (v i g) := by
  apply RationalWordInputsFP.readAt_agrees z (encodeRows v) (v i g)
    (3 * (N * i.val + g.val)) _ _ _ (FixedBlockWordSlices.rows_slice v i g)
  · simp [Function.comp_apply, hr, values, packet]
  · simp [hr, ha, hb]
  · rw [encodeRows_length, Nat.mul_assoc]
    have h := (finProdFinEquiv (i,g)).isLt
    change g.val + N * i.val < N * N at h
    omega

theorem coordinateAt_correct {N : ℕ} (v : Fin N → Fin N → ℚ) (δ P : ℚ)
    (s : Fin (stateDimension N) → ℚ) (z : Word)
    (root : Word → Word) (a : Word → ℕ) (j : Fin (stateDimension N))
    (hr : root z = packet v δ P s) (ha : a z = j.val) :
    coordinateAt root a z = rat (s j) := by
  apply RationalWordInputsFP.readAt_agrees z (encodeVector s) (s j) (3 * j.val)
    _ _ _ (FixedBlockWordSlices.vector_slice s j)
  · simp [Function.comp_apply, hr, coordinates, packet]
  · rw [ha]
  · rw [encodeVector_length]
    omega

end FairDivision.FE.MixedManna.DivisibleMembership.SquareWords
