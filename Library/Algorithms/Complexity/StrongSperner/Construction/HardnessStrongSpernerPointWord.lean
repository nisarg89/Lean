import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerTwoSignWitness
import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Boolean words for finite StrongSperner point witnesses

Each coordinate is a self-delimiting natural number checked against its
grid side. A point is a fixed-length coordinate table, and an answer is a
fixed-length table of points. The decoder rejects truncated, out-of-range,
and trailing data. The source instance supplies the dimension and side;
there is no untrusted count field in the answer word.

This codec is independent of the labeling circuit and of the eventual
polynomial-time machine proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One bounded grid coordinate in FE's existing binary natural frame. -/
def strongSpernerCoordBits {M : ℕ} (v : Fin M) : List Bool :=
  FairDivision.FE.lengthPrefixedNatBits v.val

/-- Read one coordinate, rejecting a value outside the grid side. -/
def decodeStrongSpernerCoordPrefix
    (M : ℕ) (bits : List Bool) : Option (Fin M × List Bool) := do
  let (v, rest) ← FairDivision.FE.decodeLengthPrefixedNatPrefix bits
  if h : v < M then
    some (⟨v, h⟩, rest)
  else
    none

/-- A genuine coordinate is recovered with any following data intact. -/
theorem decodeStrongSpernerCoordPrefix_append
    {M : ℕ} (v : Fin M) (tail : List Bool) :
    decodeStrongSpernerCoordPrefix M
      (strongSpernerCoordBits v ++ tail) = some (v, tail) := by
  simp [decodeStrongSpernerCoordPrefix, strongSpernerCoordBits,
    FairDivision.FE.decodeLengthPrefixedNatPrefix_append, v.isLt]

/-- A framed coordinate outside the declared grid side is rejected,
regardless of what follows it. -/
theorem decodeStrongSpernerCoordPrefix_outOfRange
    (M v : ℕ) (tail : List Bool) (hlarge : M ≤ v) :
    decodeStrongSpernerCoordPrefix M
      (FairDivision.FE.lengthPrefixedNatBits v ++ tail) = none := by
  have hnot : ¬v < M := Nat.not_lt.mpr hlarge
  simp [decodeStrongSpernerCoordPrefix,
    FairDivision.FE.decodeLengthPrefixedNatPrefix_append, hnot]

/-- Write exactly `N` grid coordinates in Fin order. -/
def strongSpernerPointBits (M : ℕ) :
    (N : ℕ) → (Fin N → Fin M) → List Bool
  | 0, _ => []
  | N + 1, point =>
      strongSpernerCoordBits (point 0) ++
        strongSpernerPointBits M N (Fin.tail point)

/-- Read exactly `N` grid coordinates, returning the unused suffix. -/
def decodeStrongSpernerPointPrefix (M : ℕ) :
    (N : ℕ) → List Bool →
      Option ((Fin N → Fin M) × List Bool)
  | 0, bits => some (Fin.elim0, bits)
  | N + 1, bits => do
      let (head, rest) ← decodeStrongSpernerCoordPrefix M bits
      let (tail, remaining) ←
        decodeStrongSpernerPointPrefix M N rest
      some (Fin.cons head tail, remaining)

/-- A point parser recovers every genuine point and preserves its tail. -/
theorem decodeStrongSpernerPointPrefix_append
    (M N : ℕ) (point : Fin N → Fin M) (tail : List Bool) :
    decodeStrongSpernerPointPrefix M N
      (strongSpernerPointBits M N point ++ tail) =
        some (point, tail) := by
  induction N generalizing tail with
  | zero =>
      have hpoint : point = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst point
      simp [strongSpernerPointBits,
        decodeStrongSpernerPointPrefix]
  | succ N ih =>
      simpa [strongSpernerPointBits,
        decodeStrongSpernerPointPrefix,
        decodeStrongSpernerCoordPrefix_append,
        List.append_assoc, ih, Fin.cons_self_tail]

/-- Write a fixed indexed table of grid points. -/
def strongSpernerPointTableBits (N M : ℕ) :
    (K : ℕ) → (Fin K → Fin N → Fin M) → List Bool
  | 0, _ => []
  | K + 1, points =>
      strongSpernerPointBits M N (points 0) ++
        strongSpernerPointTableBits N M K (Fin.tail points)

/-- Read a fixed indexed point table, preserving the unused suffix. -/
def decodeStrongSpernerPointTable (N M : ℕ) :
    (K : ℕ) → List Bool →
      Option ((Fin K → Fin N → Fin M) × List Bool)
  | 0, bits => some (Fin.elim0, bits)
  | K + 1, bits => do
      let (head, rest) ← decodeStrongSpernerPointPrefix M N bits
      let (tail, remaining) ←
        decodeStrongSpernerPointTable N M K rest
      some (Fin.cons head tail, remaining)

/-- The fixed table parser recovers every point in its original order. -/
theorem decodeStrongSpernerPointTable_append
    (N M K : ℕ)
    (points : Fin K → Fin N → Fin M) (tail : List Bool) :
    decodeStrongSpernerPointTable N M K
      (strongSpernerPointTableBits N M K points ++ tail) =
        some (points, tail) := by
  induction K generalizing tail with
  | zero =>
      have hpoints : points = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst points
      simp [strongSpernerPointTableBits,
        decodeStrongSpernerPointTable]
  | succ K ih =>
      simpa [strongSpernerPointTableBits,
        decodeStrongSpernerPointTable,
        decodeStrongSpernerPointPrefix_append,
        List.append_assoc, ih, Fin.cons_self_tail]

/-- The released answer format contains exactly two sign witnesses per
coordinate, negative first and positive second. -/
def strongSpernerTwoSignAnswerBits
    {N M : ℕ} (points : Fin (N + N) → Fin N → Fin M) :
    List Bool :=
  strongSpernerPointTableBits N M (N + N) points

/-- Parse an answer word only if it has exactly the required point table
and no trailing bits. -/
def decodeStrongSpernerTwoSignAnswerWord
    (N M : ℕ) (bits : List Bool) :
    Option (Fin (N + N) → Fin N → Fin M) := do
  let (points, rest) ←
    decodeStrongSpernerPointTable N M (N + N) bits
  if rest.isEmpty then some points else none

/-- Every genuine fixed-size answer has an exact Boolean round trip. -/
theorem decodeStrongSpernerTwoSignAnswerWord_roundtrip
    {N M : ℕ} (points : Fin (N + N) → Fin N → Fin M) :
    decodeStrongSpernerTwoSignAnswerWord N M
      (strongSpernerTwoSignAnswerBits points) = some points := by
  have htable : decodeStrongSpernerPointTable N M (N + N)
      (strongSpernerPointTableBits N M (N + N) points) = some (points, []) := by
    simpa only [List.append_nil] using
      decodeStrongSpernerPointTable_append N M (N + N) points []
  simp [decodeStrongSpernerTwoSignAnswerWord,
    strongSpernerTwoSignAnswerBits, htable]

/-- A genuine answer followed by extra bits is not a standalone
answer word. This prevents an answer parser from silently ignoring a
second appended witness. -/
theorem decodeStrongSpernerTwoSignAnswerWord_trailing
    {N M : ℕ} (points : Fin (N + N) → Fin N → Fin M)
    (extra : List Bool) (hne : extra ≠ []) :
    decodeStrongSpernerTwoSignAnswerWord N M
      (strongSpernerTwoSignAnswerBits points ++ extra) = none := by
  have htable := decodeStrongSpernerPointTable_append
    N M (N + N) points extra
  simp [decodeStrongSpernerTwoSignAnswerWord,
    strongSpernerTwoSignAnswerBits, htable, hne]

/-- Semantic answer checker for a fixed promised labeling. -/
def StrongSpernerLabel.IsTwoSignAnswerWord
    {N M : ℕ} (S : StrongSpernerLabel N M)
    (word : List Bool) : Prop :=
  ∃ points : Fin (N + N) → Fin N → Fin M,
    decodeStrongSpernerTwoSignAnswerWord N M word = some points ∧
      S.IsSolution points

end FairDivision.FE.Hardness
