import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPDetectedTightMaskWord

/-!
# Fixed-size KKT program mask is the indexed Boolean word

The canonical masked LP reads one Boolean entry for each literal FE QP
row. This equality identifies the program's mask function with the
fixed-length word that a later costed row loop will produce.

This file is
-/

set_option autoImplicit false

namespace FairDivision.FE

theorem spernerQPPaddedDetectedMask_eq_word_get
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) (row : SpernerQPRow n m) :
    spernerQPPaddedDetectedMask v rho M₀ w x D C row =
      (spernerQPDetectedTightMaskWord v rho M₀ w x D C).get
        ⟨((spernerQPRowFinEquiv n m) row).val,
          by simpa [spernerQPDetectedTightMaskWord] using
            ((spernerQPRowFinEquiv n m) row).isLt⟩ := by
  exact (spernerQPDetectedTightMaskWord_get
    v rho M₀ w x D C ((spernerQPRowFinEquiv n m) row)).symm

end FairDivision.FE
