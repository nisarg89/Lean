import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoOwnerWords
import ArithmeticPrograms.Rational.RationalTableFlatValues
import Lax109476Proofs.RamMatrixStorage

/-! The unchanged canonical owner bound and valuation flattening identities
moved once from FixedAgentOrdinaryFairnessInputCopyRAM. Input readers use
these word-data facts without importing the complete fairness computation;
the original physical copy facade reexports both original names. -/

set_option autoImplicit false

namespace FairDivision.FE

theorem ordinaryOwnerWords_bound
    {n m : ℕ} (A : Allocation n m)
    (B : ℕ) (hnB : n < B) :
    ∀ w ∈ rationalParetoOwnerWords A, w < B := by
  intro w hw
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hw
  exact (A g).isLt.trans hnB

theorem ordinaryValuationFlat_eq_flatten
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    List.ofFn (fixedAgentFlatRationalValues v) =
      Lax109476Proofs.RamMatrixStorage.flatten v := by
  rfl

end FairDivision.FE
