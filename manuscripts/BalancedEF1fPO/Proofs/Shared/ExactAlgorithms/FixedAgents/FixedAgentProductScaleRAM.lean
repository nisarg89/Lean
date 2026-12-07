import Lax109476Proofs.RamDenominatorBlock
import Lax109476Proofs.RamScaleBlock

/-!
# Costed product scaling of an already loaded rational FE vector

The pinned Lax package supplies the two counted heavy phases. This
wrapper connects their registers: multiply all entry denominators, copy
the product into `scale.factor`, and scale each rational entry into a
separate preallocated array. The input loader and the remaining FE
parameter calculations are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamDenominatorProduct
open Lax109476Proofs.RamDenominatorBlock
open Lax109476Proofs.RamScaleArray
open Lax109476Proofs.RamScaleBlock
open Lax109476Proofs.RationalArithmeticBounds

/-- Product-fold then exact rational scaling, on preloaded arrays. -/
def fixedAgentProductScaleProgram : Com :=
  .seq (productBlock "fe.reference" "coordinate.n")
    (.seq (.assign "scale.factor" (.var "den.value"))
      (scaleBlock "fe.reference" "fe.scaled" "coordinate.n"))

/-- The registered product and scale blocks compose with explicit
instruction cost and no external arithmetic oracle. The source rational
array and preallocated destination arrays must already exist. -/
theorem fixedAgentProductScaleProgram_spec
    (B M N : ℕ) (v : Fin N → ℚ)
    (hM : 1 ≤ M) (hNB : N < B)
    (hB : 2 * M ^ 2 + 3 < B)
    (hv : ∀ i, Height (v i) M)
    (hD : product v ≤ M) :
    Spec B
      (fun σ =>
        Represents "fe.reference" (List.ofFn v) σ ∧
        (σ.arrs "fe.scaled.s").length = N ∧
        (σ.arrs "fe.scaled.n").length = N ∧
        (σ.arrs "fe.scaled.d").length = N ∧
        σ.vars "coordinate.n" = N ∧
        σ.vars "den.value" = 1)
      fixedAgentProductScaleProgram
      (fun _ τ =>
        Represents "fe.scaled" (List.ofFn (scaled v (product v))) τ)
      ((13 * N + 8) + 2 + ((72 * M.size + 135) * N + 26)) := by
  have hProdB : product v < B :=
    hD.trans_lt (by nlinarith [hM, hB])
  have hProd := productBlock_spec B 1 N
    "fe.reference" "coordinate.n" v (by decide) hNB
    (by simpa using hProdB)
  have hDisjoint : Lax109476Proofs.RamCopy.Disjoint
      "fe.reference" "fe.scaled" := by
    simp [Lax109476Proofs.RamCopy.Disjoint,
      Lax109476Proofs.RamCopy.suffixes]
  have hScale := scaleBlock_spec B M N (product v)
    "fe.reference" "fe.scaled" "coordinate.n" v
    hM hNB hB hv hD hDisjoint
  intro σ ⟨hReference, hAllocS, hAllocN, hAllocD,
    hCount, hInitial⟩
  obtain ⟨τ, hRunProduct, hValue, _hFields, hArrays⟩ :=
    hProd σ ⟨hReference, hInitial, hCount⟩
  have hCountτ : τ.vars "coordinate.n" = N :=
    (hRunProduct.frame_var "coordinate.n" (by decide)).trans hCount
  have hValueExact : τ.vars "den.value" = product v := by
    simpa only [one_mul] using hValue
  have hValueB : τ.vars "den.value" < B := by
    simpa only [hValueExact] using hProdB
  have hRunFactor : Run B
      (.assign "scale.factor" (.var "den.value")) τ
      (τ.setVar "scale.factor" (product v)) 2 := by
    simpa only [hValueExact, Expr.size] using
      (Run.assign (x := "scale.factor") (evalB_var (B := B) (σ := τ)
        (x := "den.value") hValueB))
  let υ := τ.setVar "scale.factor" (product v)
  have hReferenceτ : Represents "fe.reference" (List.ofFn v) τ := by
    simpa only [Represents, hArrays] using hReference
  have hReferenceυ : Represents "fe.reference" (List.ofFn v) υ := by
    simpa only [υ, Represents, arrs_setVar] using hReferenceτ
  have hCountυ : υ.vars "coordinate.n" = N := by
    simpa [υ, Env.setVar] using hCountτ
  have hFactorυ : υ.vars "scale.factor" = product v := by
    simp [υ, Env.setVar]
  obtain ⟨ω, hRunScale, hScaled, _hScaleFields,
    _hScaleFactor, _hScaleArrays⟩ :=
    hScale υ ⟨hReferenceυ,
      by simpa [υ, hArrays] using hAllocS,
      by simpa [υ, hArrays] using hAllocN,
      by simpa [υ, hArrays] using hAllocD,
      hCountυ, hFactorυ⟩
  exact ⟨ω, by
      simpa only [fixedAgentProductScaleProgram, Nat.add_assoc] using
        hRunProduct.seq (hRunFactor.seq hRunScale),
    hScaled⟩

end FairDivision.FE
