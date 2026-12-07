import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisWitness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakInequalityBasisSearch

/-!
# Exact rational witness for finite weak inequalities

This composition decodes the first passing standard-form Cramer basis into
a rational point of the unrestricted weak-inequality system. It is a total
computable `Option` procedure, but its generic determinant calls are not yet
certified polynomial bit-time.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Return a rational feasible vector for `b ≤ A x`, if one exists. -/
def weakWitnessSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) :
    Option (Fin c → ℚ) :=
  (standardBasisWitnessSearch (weakSlackFinMatrix A) b).map fun z =>
    weakSlackDecode (z ∘ (weakSlackFinEquiv r c).symm)

/-- Every returned vector satisfies the original weak inequalities. -/
theorem weakWitnessSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) (h : weakWitnessSearch A b = some x) :
    WeakFeasible A b x := by
  unfold weakWitnessSearch at h
  cases hbase : standardBasisWitnessSearch (weakSlackFinMatrix A) b with
  | none => simp [hbase] at h
  | some z =>
      have hx : weakSlackDecode
          (z ∘ (weakSlackFinEquiv r c).symm) = x := by
        simpa [hbase] using h
      rw [← hx]
      have hz := standardBasisWitnessSearch_sound
        (weakSlackFinMatrix A) b z hbase
      exact weakSlackDecode_feasible A b
        (z ∘ (weakSlackFinEquiv r c).symm)
        ((weakSlackFin_feasible_iff A b z).mp hz)

/-- Every feasible rational system returns a rational witness. -/
theorem weakWitnessSearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) (hx : WeakFeasible A b x) :
    weakWitnessSearch A b ≠ none := by
  let z := (weakSlackEncode A b x) ∘ weakSlackFinEquiv r c
  have hz : StandardFeasible (weakSlackFinMatrix A) b z :=
    (weakSlackFin_feasible_iff A b z).mpr (by
      simpa [z, Function.comp_def] using weakSlackEncode_feasible A b x hx)
  have hbase := standardBasisWitnessSearch_complete
    (weakSlackFinMatrix A) b (weakSlackFinMatrix_span A) z hz
  unfold weakWitnessSearch
  cases h : standardBasisWitnessSearch (weakSlackFinMatrix A) b with
  | none => exact (hbase h).elim
  | some y => simp [h]

end FairDivision.FE
