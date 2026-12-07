import Mathlib.Data.List.GetD
import ArithmeticPrograms.Rational.RationalDimensionStream

/-!
# Reconstructing a dependent rational valuation table

The encoded entries are row-major. Mathlib's `List.ofFn_mul` and
`finProdFinEquiv` supply the rectangular indexing. The default value in
`tableOfEntries` matters only for malformed input: exact encoded input has
precisely `n*m` entries, so the round-trip theorem never reaches it.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Recover an `n`-by-`m` table from a flat row-major list. -/
def tableOfEntries (n m : ℕ) (entries : List ℚ) :
    Fin n → Fin m → ℚ :=
  fun i j => entries.getD (finProdFinEquiv (i, j)).val 0

private theorem rowIndex_eq_prodEquiv {n m : ℕ}
    (i : Fin n) (j : Fin m)
    (h : i.val * m + j.val < n * m) :
    (⟨i.val * m + j.val, h⟩ : Fin (n * m)) =
      finProdFinEquiv (i, j) := by
  apply Fin.ext
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- The existing row-major entry list is Mathlib's rectangular `ofFn`
layout, indexed by the finite-product equivalence. -/
theorem rationalTableEntries_eq_ofFn {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableEntries v =
      List.ofFn (fun k : Fin (n * m) =>
        v (finProdFinEquiv.symm k).1
          (finProdFinEquiv.symm k).2) := by
  rw [List.ofFn_mul]
  simp [rationalTableEntries, List.ofFn_eq_map,
    List.flatMap, rowIndex_eq_prodEquiv]

/-- Reconstructing the written row-major list recovers the input table. -/
theorem tableOfEntries_rationalTableEntries {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    tableOfEntries n m (rationalTableEntries v) = v := by
  funext i j
  rw [rationalTableEntries_eq_ofFn]
  unfold tableOfEntries
  have hidx : (finProdFinEquiv (i, j)).val < n * m :=
    (finProdFinEquiv (i, j)).isLt
  rw [List.getD_eq_getElem _ _ (by simpa using hidx)]
  simp only [List.getElem_ofFn]
  change v (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = v i j
  simp

/-- A parsed instance packages its two dependent dimensions, valuation
table, and the unconsumed tail of the stream. -/
abbrev RationalDecodedInstance :=
  Σ n : ℕ, Σ m : ℕ, (Fin n → Fin m → ℚ) × List Bool

/-- Decode the framed dimensions and their known number of entries. -/
def decodeRationalInstancePrefix (bits : List Bool) :
    Option RationalDecodedInstance := do
  let ((n, m), rest) ← decodeRationalDimensionsPrefix bits
  let (entries, tail) ← decodeRationalEntries (n * m) rest
  pure ⟨n, m, (tableOfEntries n m entries, tail)⟩

/-- The concrete instance encoding round-trips while preserving following
bits, including for empty agent or item sets. -/
theorem decodeRationalInstancePrefix_append {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (tail : List Bool) :
    decodeRationalInstancePrefix (rationalInstanceBits v ++ tail) =
      some ⟨n, m, (v, tail)⟩ := by
  unfold decodeRationalInstancePrefix
  simp only [rationalInstanceBits]
  rw [List.append_assoc
    (lengthPrefixedNatBits n ++ lengthPrefixedNatBits m)
    (rationalTableBits v) tail]
  rw [decodeRationalDimensionsPrefix_append n m (rationalTableBits v ++ tail)]
  simp [decodeRationalTableEntries_append,
    tableOfEntries_rationalTableEntries]

end FairDivision.FE
