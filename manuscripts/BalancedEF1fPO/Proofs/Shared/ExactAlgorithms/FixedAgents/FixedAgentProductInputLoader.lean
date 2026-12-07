import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentValuationWordData
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseSelectedMinorReferenceReaderCore
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseSelectedMinorOrdinaryHeaderRAM
import ArithmeticPrograms.Rational.RationalTableFlatValues

/-!
# Valuation-only word input for the product-scaled FE preprocessor

The source valuation input contains the item count and three canonical
rational field blocks. The perturbation radius and selected-minor family
are computed after this loader; neither is an input oracle. Array extents
are supplied by the verified RAM memory layout, as with the existing
selected-minor reader.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Read exactly the valuation fields; the radius is absent from this tape. -/
def fixedAgentReadValuationBlocks : Com :=
  .seq sparseFEReadOrdinaryHeader sparseFEReadReferenceBlocks

/-- The counted valuation-only reader leaves no unread payload word. -/
theorem fixedAgentReadValuationBlocks_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (B M : ℕ) (h1 : 1 < B) (hMB : M < B)
    (hmB : m < B) (hNB : n * m < B)
    (hHeight : ∀ q ∈ List.ofFn (fixedAgentFlatRationalValues v),
      Height q M) :
    Spec B
      (fun σ =>
        σ.inp = fixedAgentValuationWordTape v ∧
        σ.arrs "fe.reference.s" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.n" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.d" = List.replicate (n * m) 0)
      fixedAgentReadValuationBlocks
      (fun _ τ =>
        Represents "fe.reference"
          (List.ofFn (fixedAgentFlatRationalValues v)) τ ∧
        τ.vars "family.m" = m ∧
        τ.vars "coordinate.n" = n * m ∧
        τ.inp = [])
      (36 * (n * m) + 32) := by
  let xs := List.ofFn (fixedAgentFlatRationalValues v)
  let referenceWords :=
    xs.map rationalSign ++
      xs.map (fun q => q.num.natAbs) ++
      xs.map (fun q => q.den)
  have hHeader := sparseFEReadOrdinaryHeader_spec
    B m xs.length referenceWords hmB
    (by simpa [xs] using hNB)
  have hReference := sparseFEReadReferenceBlocks_spec
    B M xs [] h1 hMB (by simpa [xs] using hNB) hHeight
  intro σ ⟨hInput, hZeroS, hZeroN, hZeroD⟩
  have hHeaderInput : σ.inp = [m, xs.length] ++ referenceWords := by
    simpa [fixedAgentValuationWordTape,
      xs, referenceWords, List.append_assoc] using hInput
  obtain ⟨υ, hrHeader, hMυ, hNυ, hInpυ, hArrυ⟩ :=
    hHeader σ hHeaderInput
  have hRefPre :
      (υ.arrs "fe.reference.s").length = xs.length ∧
      (υ.arrs "fe.reference.n").length = xs.length ∧
      (υ.arrs "fe.reference.d").length = xs.length ∧
      υ.arrs "fe.reference.s" = List.replicate xs.length 0 ∧
      υ.arrs "fe.reference.n" = List.replicate xs.length 0 ∧
      υ.arrs "fe.reference.d" = List.replicate xs.length 0 ∧
      υ.vars "coordinate.n" = xs.length ∧
      υ.inp = xs.map rationalSign ++
        xs.map (fun q => q.num.natAbs) ++
        xs.map (fun q => q.den) ++ [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hNυ, ?_⟩
    · rw [hArrυ, hZeroS]; simp [xs]
    · rw [hArrυ, hZeroN]; simp [xs]
    · rw [hArrυ, hZeroD]; simp [xs]
    · rw [hArrυ, hZeroS]; simp [xs]
    · rw [hArrυ, hZeroN]; simp [xs]
    · rw [hArrυ, hZeroD]; simp [xs]
    · simpa [referenceWords, List.append_assoc] using hInpυ
  obtain ⟨τ, hrReference, hRepτ, hInpτ, hNτ⟩ :=
    hReference υ hRefPre
  have hMτ : τ.vars "family.m" = m := by
    rw [hrReference.frame_var "family.m" (by decide)]
    exact hMυ
  refine ⟨τ, ?_, hRepτ, hMτ,
    by simpa [xs] using hNτ, hInpτ⟩
  have hlen : xs.length = n * m := by simp [xs]
  have hcost : 2 + (36 * xs.length + 30) = 36 * (n * m) + 32 := by
    rw [hlen]
    omega
  simpa only [fixedAgentReadValuationBlocks, hcost] using
    hrHeader.seq hrReference

end FairDivision.FE
