import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPDetectedTightMask

/-!
# Fixed-length word for FE active-row detection

The detected-row mask has exactly one Boolean bit per literal QP row, in
the computable numbering already used for the FE matrix. This gives the
semantic word that a costed row loop must produce.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Boolean mask in the fixed QP row order. -/
def spernerQPDetectedTightMaskWord {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) : List Bool :=
  List.ofFn (spernerQPDetectedTightMask v rho M₀ w x D C)

/-- The mask word reserves exactly one bit for every FE QP row. -/
theorem spernerQPDetectedTightMaskWord_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) :
    (spernerQPDetectedTightMaskWord v rho M₀ w x D C).length =
      spernerQPRowCount n m := by
  simp [spernerQPDetectedTightMaskWord]

/-- Reading the numbered bit recovers the exact rational slack test. -/
theorem spernerQPDetectedTightMaskWord_get {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) (i : Fin (spernerQPRowCount n m)) :
    (spernerQPDetectedTightMaskWord v rho M₀ w x D C).get
      ⟨i.val, by simpa [spernerQPDetectedTightMaskWord] using i.isLt⟩ =
      spernerQPDetectedTightMask v rho M₀ w x D C i := by
  simp [spernerQPDetectedTightMaskWord, List.get_ofFn]

end FairDivision.FE
