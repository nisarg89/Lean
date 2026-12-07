import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductInputLoader
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEAdapter

/-!
# Counted valuation-to-integer preprocessing

A single IMP+ command reads the ordinary rational FE table, initializes
the denominator product to one, multiplies the input denominators, and
scales every entry. The output is the exact direct integer table used by
the FE mathematical wrapper. The input and destination arrays have
preallocated extents in the RAM layout. Radius computation, family
serialization, and Turing transport follow in separate modules.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- One source command for every agent count and item count. -/
def fixedAgentProductPreprocessor : Com :=
  .seq fixedAgentReadValuationBlocks
    (.seq (.assign "den.value" (.lit 1))
      fixedAgentProductScaleProgram)

/-- The complete counted preprocessing contract. It requires only the
ordinary valuation words, preallocated array extents, and numeric
word-fit hypotheses. No denominator or integer table is supplied. -/
theorem fixedAgentProductPreprocessor_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (B M : ℕ) (h1 : 1 < B) (hMB : M < B)
    (hmB : m < B) (hNB : n * m < B)
    (hM : 1 ≤ M) (hB : 2 * M ^ 2 + 3 < B)
    (hHeight : ∀ q ∈ List.ofFn (fixedAgentFlatRationalValues v),
      Height q M)
    (hv : ∀ t, Height (fixedAgentFlatRationalValues v t) M)
    (hD : fixedAgentProductDenominator v ≤ M) :
    Spec B
      (fun σ =>
        σ.inp = fixedAgentValuationWordTape v ∧
        σ.arrs "fe.reference.s" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.n" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.d" = List.replicate (n * m) 0 ∧
        (σ.arrs "fe.scaled.s").length = n * m ∧
        (σ.arrs "fe.scaled.n").length = n * m ∧
        (σ.arrs "fe.scaled.d").length = n * m)
      fixedAgentProductPreprocessor
      (fun _ τ =>
        Represents "fe.scaled"
          (List.ofFn fun t : Fin (n * m) =>
            let p : Fin n × Fin m := finProdFinEquiv.symm t
            (fixedAgentProductIntegerValues v p.1 p.2 : ℚ)) τ ∧
        τ.vars "family.m" = m ∧
        τ.vars "coordinate.n" = n * m ∧
        τ.inp = [])
      ((36 * (n * m) + 32) + 2 +
        ((13 * (n * m) + 8) + 2 +
          ((72 * M.size + 135) * (n * m) + 26))) := by
  have hRead := fixedAgentReadValuationBlocks_spec
    v B M h1 hMB hmB hNB hHeight
  have hScale := fixedAgentProductScaleFE_spec
    v B M hM hNB hB hv hD
  intro σ ⟨hInput, hReferenceS, hReferenceN, hReferenceD,
    hScaledS, hScaledN, hScaledD⟩
  obtain ⟨υ, hrRead, hRepυ, hMυ, hNυ, hInpυ⟩ :=
    hRead σ ⟨hInput, hReferenceS, hReferenceN, hReferenceD⟩
  have hDestS : (υ.arrs "fe.scaled.s").length = n * m := by
    rw [hrRead.frame_arr "fe.scaled.s" (by decide)]
    exact hScaledS
  have hDestN : (υ.arrs "fe.scaled.n").length = n * m := by
    rw [hrRead.frame_arr "fe.scaled.n" (by decide)]
    exact hScaledN
  have hDestD : (υ.arrs "fe.scaled.d").length = n * m := by
    rw [hrRead.frame_arr "fe.scaled.d" (by decide)]
    exact hScaledD
  let ρ := υ.setVar "den.value" 1
  have hrOne : Run B (.assign "den.value" (.lit 1)) υ ρ 2 := by
    simpa [ρ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := υ) h1))
  have hRepρ : Represents "fe.reference"
      (List.ofFn (fixedAgentFlatRationalValues v)) ρ := by
    simpa only [ρ, Represents, arrs_setVar] using hRepυ
  have hNρ : ρ.vars "coordinate.n" = n * m := by
    simpa [ρ, Env.setVar] using hNυ
  obtain ⟨τ, hrScale, hScaledτ⟩ :=
    hScale ρ ⟨hRepρ,
      by simpa [ρ] using hDestS,
      by simpa [ρ] using hDestN,
      by simpa [ρ] using hDestD,
      hNρ, by simp [ρ, Env.setVar]⟩
  have hMτ : τ.vars "family.m" = m := by
    rw [hrScale.frame_var "family.m" (by decide)]
    simpa [ρ, Env.setVar] using hMυ
  have hNτ : τ.vars "coordinate.n" = n * m := by
    rw [hrScale.frame_var "coordinate.n" (by decide)]
    exact hNρ
  have hInpτ : τ.inp = [] := by
    rw [hrScale.frame_inp (by decide)]
    simpa [ρ] using hInpυ
  refine ⟨τ, ?_, hScaledτ, hMτ, hNτ, hInpτ⟩
  have hClock :
      (36 * (n * m) + 32) +
          (2 + ((13 * (n * m) + 8) + 2 +
            ((72 * M.size + 135) * (n * m) + 26))) =
        (36 * (n * m) + 32) + 2 +
          ((13 * (n * m) + 8) + 2 +
            ((72 * M.size + 135) * (n * m) + 26)) := by omega
  simpa only [fixedAgentProductPreprocessor, hClock] using
    hrRead.seq (hrOne.seq hrScale)

end FairDivision.FE
