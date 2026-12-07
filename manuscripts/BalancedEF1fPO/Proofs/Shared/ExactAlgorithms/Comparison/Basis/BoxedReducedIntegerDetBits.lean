import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixReducedCount
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedOutputBits

/-!
# Selected boxed determinant sizes

The boxed scan's selected original-variable square has at most `c` rows.
Once a common rational denominator produces an integer square and integer
right-hand side of entry height `B`, both determinant operands and the
canonical rational Cramer quotient have polynomial binary length. This
module does not yet assert that the executable comparison-prefix matrix has
been integerized with a particular `B`.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- An integer square indexed by the selected boxed variables has a short
determinant whenever its entries have bounded magnitude. -/
theorem boxedSelectedIntegerDet_bits_le {r c : ℕ}
    (S : Finset (Fin (c + (r + c))))
    (C : Matrix (boxedBasisVariableColumns S)
      (boxedBasisVariableColumns S) ℤ)
    (B : ℕ) (hentry : ∀ i j, |C i j| ≤ (B : ℤ)) :
    Nat.size C.det.natAbs ≤
      2 + (c + c) * ((c + c) + Nat.size B) := by
  apply reducedWeakSlack_integerDet_bits_le C c B
  · simpa only [Fintype.card_coe] using
      le_trans (boxedBasisVariableColumns_card_le S) (by omega : c ≤ c + c)
  · exact hentry

/-- The column-replaced Cramer numerator obeys the same size bound. -/
theorem boxedSelectedIntegerCramerNumerator_bits_le {r c : ℕ}
    (S : Finset (Fin (c + (r + c))))
    (C : Matrix (boxedBasisVariableColumns S)
      (boxedBasisVariableColumns S) ℤ)
    (b : boxedBasisVariableColumns S → ℤ)
    (i : boxedBasisVariableColumns S)
    (B : ℕ) (hentry : ∀ u v, |C u v| ≤ (B : ℤ))
    (hb : ∀ u, |b u| ≤ (B : ℤ)) :
    Nat.size (C.updateCol i b).det.natAbs ≤
      2 + (c + c) * ((c + c) + Nat.size B) := by
  apply boxedSelectedIntegerDet_bits_le S (C.updateCol i b) B
  intro u v
  by_cases hvi : v = i
  · simpa [Matrix.updateCol_apply, hvi] using hb u
  · simpa [Matrix.updateCol_apply, hvi] using hentry u v

/-- The canonical rational output of the selected integer Cramer solve has
short numerator and denominator. -/
theorem boxedSelectedIntegerCramerOutput_bits_le {r c : ℕ}
    (S : Finset (Fin (c + (r + c))))
    (C : Matrix (boxedBasisVariableColumns S)
      (boxedBasisVariableColumns S) ℤ)
    (b : boxedBasisVariableColumns S → ℤ)
    (i : boxedBasisVariableColumns S)
    (B : ℕ) (hentry : ∀ u v, |C u v| ≤ (B : ℤ))
    (hb : ∀ u, |b u| ≤ (B : ℤ))
    (hdet : C.det ≠ 0) :
    let q := finiteRationalCramerCandidate
      (C.map (fun a : ℤ => (a : ℚ))) (fun j => (b j : ℚ)) i
    Nat.size q.num.natAbs + Nat.size q.den ≤
      2 * (2 + (c + c) * ((c + c) + Nat.size B)) := by
  apply finiteRationalCramerCandidate_intCast_bits_le C b i c B
  · simpa only [Fintype.card_coe] using
      le_trans (boxedBasisVariableColumns_card_le S) (by omega : c ≤ c + c)
  · exact hentry
  · exact hb
  · exact hdet

end FairDivision.FE
