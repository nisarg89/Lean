import ArithmeticPrograms.Rational.RationalTableEntryCountBits
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridInputWordSize
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableFlatten
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableDynamicCanonicalRAM
import Mathlib.Tactic

/-!
# One polynomial bit width for direct FE input parsing

The full physical query pays for the outer frame, both dimension
headers, every rational terminator, and the padded point field. A
machine-word cap `2^(L+3)` therefore covers each parsed count and
every input-prefix test used by the direct-stream implementation.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridDirectStreamWordBound

open CRNT.Analysis.SpernerN

/-- All dimensions and suffix lengths are bounded by the actual query. -/
theorem directStream_components_le_length
    {d q m : ℕ} (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d q) :
    let L := (kuhnLabelQueryInputWord
      (rationalInstanceBits v) (kuhnTopPointQueryList p)).length
    (rationalInstanceBits v).length ≤ L ∧
    (d + 1).size ≤ L ∧ m.size ≤ L ∧
    ((d + 1) * m) ≤ L ∧
    ((rationalTableBits v ++
      kuhnTopPointQueryList p).length) ≤ L := by
  dsimp only
  let I := (rationalInstanceBits v).length
  let T := (rationalTableBits v).length
  let P := kuhnCellWordBits d q
  let L := (kuhnLabelQueryInputWord
    (rationalInstanceBits v) (kuhnTopPointQueryList p)).length
  have hI : I = (2 * (d + 1).size + 1) +
      (2 * m.size + 1) + T := by
    simpa only [I, T, rationalTableBits_length] using rationalInstanceBits_length v
  have hL : L = 2 * I.size + 1 + I + P := by
    simpa [L, I, P] using canonicalRawGridQuery_length v p
  have hP := kuhnTopPointQueryList_length p
  have hcount := table_count_le_bits v
  change (d + 1) * m ≤ T at hcount
  simp only [List.length_append, hP]
  change I ≤ L ∧ (d + 1).size ≤ L ∧ m.size ≤ L ∧
    (d + 1) * m ≤ L ∧ T + P ≤ L
  omega

/-- The same cap satisfies the outer and inner binary-header guards,
the table reader's whole-suffix guard, and the point-width guards. -/
theorem directStream_word_guards
    {d q m : ℕ} (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d q) :
    let L := (kuhnLabelQueryInputWord
      (rationalInstanceBits v) (kuhnTopPointQueryList p)).length
    let B := 2 ^ (L + 3)
    2 ^ (Nat.size (rationalInstanceBits v).length + 1) < B ∧
    2 ^ (Nat.size (d + 1) + 1) < B ∧
    2 ^ (Nat.size m + 1) < B ∧
    2 ^ ((rationalTableBits v ++
      kuhnTopPointQueryList p).length + 1) < B ∧
    (d + 1) * m < B ∧
    kuhnCellWordBits d q < B ∧
    (rationalTableBits v ++
      kuhnTopPointQueryList p).length < B := by
  dsimp only
  let L := (kuhnLabelQueryInputWord
    (rationalInstanceBits v) (kuhnTopPointQueryList p)).length
  let B := 2 ^ (L + 3)
  have hComponents :
      (rationalInstanceBits v).length ≤ L ∧
      (d + 1).size ≤ L ∧ m.size ≤ L ∧ (d + 1) * m ≤ L ∧
      (rationalTableBits v ++ kuhnTopPointQueryList p).length ≤ L :=
    directStream_components_le_length v p
  obtain ⟨hI, hnSize, hmSize, hcount, htail⟩ := hComponents
  have hISize : Nat.size (rationalInstanceBits v).length ≤ L :=
    (Nat.size_le.mpr (rationalInstanceBits v).length.lt_two_pow_self).trans hI
  have hPow : 2 ^ (L + 2) < B := by
    dsimp [B]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hsmall (k : ℕ) (hk : k ≤ L + 1) :
      2 ^ k < B :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt hPow
  have htailPow :
      2 ^ ((rationalTableBits v ++
        kuhnTopPointQueryList p).length + 1) < B :=
    hsmall _ (by omega)
  have hP : kuhnCellWordBits d q ≤ L :=
    kuhnCellWordBits_le_canonicalRawGridQuery_length v p
  have hLB : L < B :=
    (Nat.lt_two_pow_self (n := L)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hsmall _ (by omega), hsmall _ (by omega),
    hsmall _ (by omega), htailPow,
    hcount.trans_lt hLB, hP.trans_lt hLB,
    htail.trans_lt hLB⟩

end FairDivision.FE.SpernerRawGridDirectStreamWordBound

#print axioms FairDivision.FE.SpernerRawGridDirectStreamWordBound.directStream_components_le_length
#print axioms FairDivision.FE.SpernerRawGridDirectStreamWordBound.directStream_word_guards
