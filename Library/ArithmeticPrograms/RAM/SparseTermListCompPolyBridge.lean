import ArithmeticPrograms.RAM.SparseTermListCoefficientScan
import CompPoly.Multivariate.Operations

/-!
# Extract a raw term list from an actual CompPoly sparse polynomial

CompPoly's published `sumToIter_eq` reconstructs the polynomial by its
ordered sparse-map fold. This module transports that fold to our duplicate-
permitting executable term-list representation. It connects term-list
arithmetic and coefficient scans to the exact FE CompPoly determinant and
specialized polynomials. Extracting the `ExtTreeMap.toList` itself is not yet
machine-costed.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Copy CompPoly's stored monomial-coefficient pairs into the raw list. -/
def sparseTermsOfCompPoly {d : ℕ}
    (p : CPoly.CMvPolynomial d ℚ) : List (SparseTerm d) :=
  p.1.toList.map (fun term => (term.1.toFinsupp, term.2))

@[simp] theorem sparseTermsOfCompPoly_length {d : ℕ}
    (p : CPoly.CMvPolynomial d ℚ) :
    (sparseTermsOfCompPoly p).length = p.1.toList.length := by
  simp [sparseTermsOfCompPoly]

private theorem sparseTerms_fold_value {d : ℕ}
    (l : List (CPoly.CMvMonomial d × ℚ))
    (acc : CPoly.CMvPolynomial d ℚ) :
    CPoly.fromCMvPolynomial
      (l.foldl (fun a term =>
        a + CPoly.CMvPolynomial.monomial term.1 term.2) acc) =
      CPoly.fromCMvPolynomial acc +
        sparseTermListValue
          (l.map (fun term => (term.1.toFinsupp, term.2))) := by
  induction l generalizing acc with
  | nil => simp [sparseTermListValue]
  | cons term rest ih =>
      simp only [List.foldl_cons, List.map_cons,
        sparseTermListValue]
      rw [ih, CPoly.map_add,
        CPoly.CMvPolynomial.fromCMvPolynomial_monomial]
      ring

/-- The copied list denotes exactly the original CompPoly polynomial. -/
theorem sparseTermsOfCompPoly_value {d : ℕ}
    (p : CPoly.CMvPolynomial d ℚ) :
    sparseTermListValue (sparseTermsOfCompPoly p) =
      CPoly.fromCMvPolynomial p := by
  have hfold := sparseTerms_fold_value p.1.toList
    (0 : CPoly.CMvPolynomial d ℚ)
  have hiter :
      p.1.toList.foldl
        (fun a term => a + CPoly.CMvPolynomial.monomial term.1 term.2)
        (0 : CPoly.CMvPolynomial d ℚ) = p := by
    simpa only [CPoly.CMvPolynomial.sumToIter,
      Std.ExtTreeMap.foldl_eq_foldl_toList] using
        (CPoly.CMvPolynomial.sumToIter_eq p)
  rw [hiter, CPoly.map_zero, zero_add] at hfold
  exact hfold.symm

/-- Consequently the counted list lookup returns the actual coefficient
of the CompPoly polynomial, even when terms cancel in a later raw list. -/
theorem countedSparseCoefficient_compPoly {d : ℕ}
    (p : CPoly.CMvPolynomial d ℚ) (mono : Fin d →₀ ℕ) :
    (countedSparseCoefficient mono (sparseTermsOfCompPoly p)).1 =
      (CPoly.fromCMvPolynomial p).coeff mono := by
  rw [countedSparseCoefficient_value,
    sparseTermsOfCompPoly_value]

end FairDivision.FE
