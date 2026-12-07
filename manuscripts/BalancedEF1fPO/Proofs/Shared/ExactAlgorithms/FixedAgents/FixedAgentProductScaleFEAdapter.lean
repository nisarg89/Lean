import ArithmeticPrograms.Rational.RationalTableFlatValues
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductIntegerTable

/-!
# FE finite-index adapter for the counted product-scaling machine

The pinned Lax product fold operates on a flat rational vector. This file
reindexes the agent-item table through Mathlib's canonical `Fin` product
equivalence and identifies the scaled machine array with the direct
integer entries used by the FE wrapper.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamDenominatorProduct
open Lax109476Proofs.RamScaleArray
open Lax109476Proofs.RationalArithmeticBounds

/-- Lax's flat product is exactly the positive denominator product used
in the FE mathematical wrapper. -/
theorem fixedAgentFlatProduct_eq_denominator {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    product (fixedAgentFlatRationalValues v) =
      fixedAgentProductDenominator v := by
  classical
  have h := Fintype.prod_equiv
    (finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm
    (fun t : Fin (n * m) => (fixedAgentFlatRationalValues v t).den)
    (fun p : Fin n × Fin m => (v p.1 p.2).den)
    (by intro t; rfl)
  simpa [product, fixedAgentProductDenominator,
    List.prod_ofFn] using h

/-- After the product scale, the represented flat rational vector is
exactly the direct product-cleared integer table. -/
theorem fixedAgentFlatScaled_eq_integer {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    scaled (fixedAgentFlatRationalValues v)
      (product (fixedAgentFlatRationalValues v)) =
      fun t =>
        let p : Fin n × Fin m := finProdFinEquiv.symm t
        (fixedAgentProductIntegerValues v p.1 p.2 : ℚ) := by
  funext t
  let p : Fin n × Fin m := finProdFinEquiv.symm t
  have h := fixedAgentProductScaledValues_eq_integer v p.1 p.2
  simpa [scaled, fixedAgentFlatRationalValues,
    fixedAgentProductScaledValues,
    fixedAgentFlatProduct_eq_denominator v,
    p, mul_comm] using h

/-- A counted FE product-scaling phase with the exact direct integer
table as its semantic output. The output-array allocation and word-fit
hypotheses are discharged by the surrounding input producer. -/
theorem fixedAgentProductScaleFE_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (B M : ℕ) (hM : 1 ≤ M)
    (hNB : n * m < B) (hB : 2 * M ^ 2 + 3 < B)
    (hv : ∀ t, Height (fixedAgentFlatRationalValues v t) M)
    (hD : fixedAgentProductDenominator v ≤ M) :
    Spec B
      (fun σ =>
        Represents "fe.reference" (List.ofFn (fixedAgentFlatRationalValues v)) σ ∧
        (σ.arrs "fe.scaled.s").length = n * m ∧
        (σ.arrs "fe.scaled.n").length = n * m ∧
        (σ.arrs "fe.scaled.d").length = n * m ∧
        σ.vars "coordinate.n" = n * m ∧
        σ.vars "den.value" = 1)
      fixedAgentProductScaleProgram
      (fun _ τ =>
        Represents "fe.scaled"
          (List.ofFn fun t : Fin (n * m) =>
            let p : Fin n × Fin m := finProdFinEquiv.symm t
            (fixedAgentProductIntegerValues v p.1 p.2 : ℚ)) τ)
      ((13 * (n * m) + 8) + 2 +
        ((72 * M.size + 135) * (n * m) + 26)) := by
  have hD' : product (fixedAgentFlatRationalValues v) ≤ M := by
    rw [fixedAgentFlatProduct_eq_denominator]
    exact hD
  have h := fixedAgentProductScaleProgram_spec B M (n * m)
    (fixedAgentFlatRationalValues v) hM hNB hB hv hD'
  simpa only [fixedAgentFlatScaled_eq_integer v] using h

end FairDivision.FE
