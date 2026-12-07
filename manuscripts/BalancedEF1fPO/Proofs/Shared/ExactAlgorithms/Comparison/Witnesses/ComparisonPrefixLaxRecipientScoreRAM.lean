import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreCompareRAM
import Lax109476Proofs.RamScalarFrame
import Mathlib.Tactic

/-!
# Costed adjusted-score arithmetic from prepared rational registers

For one item and agent, the exact score is `β_i*w_ig - ζ_i`.
The input register contract supplies `β_i` in `left`, `w_ig` in
`right`, and `ζ_i` in a separate reduced rational bank. The fixed
IMP+ command multiplies, transfers the product, reads the potential,
and subtracts. Every arithmetic subroutine and the preservation of
that potential bank are supplied by proved Lax RAM lemmas.

This is one arithmetic leaf; selecting agent-item entries from the
physical input arrays and writing the score into a reusable bank are
separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.ComparisonRecipientScoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamScalarFrame

/-- A fixed command for one exact adjusted score. -/
def computeScore : Com :=
  .seq Lax109476Proofs.RamRational.multiplyFraction
    (.seq resultToLeft
      (.seq (readRight "score.zeta")
        subtractFraction))

/-- Exact score production with an explicit arithmetic instruction
count. The stated numeric cap isolates all word-overflow obligations. -/
theorem computeScore_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    (B M : ℕ)
    (hM : 1 ≤ M)
    (hMB : M < B)
    (hProductB : M * M < B)
    (hMulB : 2 * M ^ 2 + 3 < B)
    (hSubB : 2 * (M * M) ^ 2 + 3 < B)
    (hw : Height (w i g) M)
    (hβ : Height (β i) M)
    (hζ : Height (ζ i) M) :
    Spec B
      (fun σ => LeftValue (β i) σ ∧
        RightValue (w i g) σ ∧
        Value "score.zeta" (ζ i) σ)
      computeScore
      (fun _ τ =>
        Lax109476Proofs.RamRational.FractionOutput
          (comparisonFaceAdjustedScore w β ζ g i) τ)
      ((72 * M.size + 64) + 6 + 6 +
        (72 * (M * M).size + 100)) := by
  intro σ hσ
  obtain ⟨hLeft, hRight, hZeta⟩ := hσ
  have hOneB : 1 < B := by omega
  have hProdHeight : Height (β i * w i g) (M * M) :=
    height_mul (β i) (w i g) M M hβ hw
  obtain ⟨τ, hMulRun, hProduct⟩ :=
    multiply_spec B M (β i) (w i g)
      hMulB hβ hw σ ⟨hLeft, hRight⟩
  have hZetaτ : Value "score.zeta" (ζ i) τ :=
    value_frame hMulRun "score.zeta" (ζ i) hZeta
      (by decide) (by decide) (by decide)
  obtain ⟨υ, hLeftRun, hProductLeft⟩ :=
    resultToLeft_spec B (β i * w i g) hOneB
      (hProdHeight.1.trans_lt hProductB)
      (hProdHeight.2.trans_lt hProductB)
      τ hProduct
  have hZetaυ : Value "score.zeta" (ζ i) υ :=
    value_frame hLeftRun "score.zeta" (ζ i) hZetaτ
      (by decide) (by decide) (by decide)
  obtain ⟨θ, hRightRun, hZetaRight⟩ :=
    readRight_spec B "score.zeta" (ζ i) hOneB
      (hζ.1.trans_lt hMB) (hζ.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint,Lax109476Proofs.RamCopy.suffixes]) υ hZetaυ
  have hProductLeftθ : LeftValue (β i * w i g) θ :=
    left_frame hRightRun (β i * w i g)
      hProductLeft (by decide) (by decide) (by decide)
  have hMM : M ≤ M * M := by
    calc
      M = M * 1 := by simp
      _ ≤ M * M := Nat.mul_le_mul_left M hM
  have hZetaHeight : Height (ζ i) (M * M) :=
    height_mono (ζ i) hζ hMM
  obtain ⟨κ, hSubRun, hScore⟩ :=
    subtract_spec B (M * M) (β i * w i g) (ζ i)
      hSubB hProdHeight hZetaHeight
      θ ⟨hProductLeftθ, hZetaRight⟩
  refine ⟨κ, ?_, ?_⟩
  · have hRun := hMulRun.seq
      (hLeftRun.seq (hRightRun.seq hSubRun))
    have hCost : (72*M.size+64)+(6+(6+(72*(M*M).size+100))) ≤
        ((72*M.size+64)+6+6+(72*(M*M).size+100)) := by omega
    exact hRun.mono hCost
  · simpa [comparisonFaceAdjustedScore] using hScore

end FairDivision.FE.ComparisonRecipientScoreRAM
