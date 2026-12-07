import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientMaskWords
import Lax109476Proofs.RamFractionInterface
import Mathlib.Tactic

/-!
# One costed exact recipient-score comparison

The score `β_i*w_ig - ζ_i` has rational height at most `2*M^3` when
all three inputs have height at most `M`. Lax's proved comparison
routine then decides whether one prepared score is no larger than
another in exactly forty IMP+ instructions under the corresponding
cross-product word cap. Loading the inputs and constructing the two
scores in registers remain separate physical loops.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamFractionInterface
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- An explicit arithmetic height cap for every rational adjusted score. -/
theorem comparisonFaceAdjustedScore_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    (M : ℕ)
    (hw : Height (w i g) M)
    (hβ : Height (β i) M)
    (hζ : Height (ζ i) M) :
    Height (comparisonFaceAdjustedScore w β ζ g i)
      (2 * M ^ 3) := by
  have hProduct := height_mul (β i) (w i g) M M hβ hw
  have hScore := height_sub (β i * w i g) (ζ i)
    (M * M) M hProduct hζ
  simpa [comparisonFaceAdjustedScore, pow_succ,
    mul_assoc, mul_comm, mul_left_comm] using hScore

/-- The imported proved rational comparator gives the exact tie-aware
order flag for two already prepared adjusted scores. -/
theorem comparisonFaceAdjustedScore_compare_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m)
    (j i : Fin n) (B M : ℕ)
    (hB : 2 * (2 * M ^ 3) ^ 2 + 3 < B)
    (hw : ∀ a : Fin n, Height (w a g) M)
    (hβ : ∀ a : Fin n, Height (β a) M)
    (hζ : ∀ a : Fin n, Height (ζ a) M) :
    Spec B
      (fun σ =>
        LeftValue (comparisonFaceAdjustedScore w β ζ g j) σ ∧
        RightValue (comparisonFaceAdjustedScore w β ζ g i) σ)
      Lax109476Proofs.RamComparison.compareFraction
      (fun _ τ => τ.vars "cmp.le" ≤ 1 ∧
        (τ.vars "cmp.le" = 1 ↔
          comparisonFaceAdjustedScore w β ζ g j ≤
            comparisonFaceAdjustedScore w β ζ g i))
      40 := by
  exact compare_spec B (2 * M ^ 3)
    (comparisonFaceAdjustedScore w β ζ g j)
    (comparisonFaceAdjustedScore w β ζ g i)
    hB
    (comparisonFaceAdjustedScore_height w β ζ g j M
      (hw j) (hβ j) (hζ j))
    (comparisonFaceAdjustedScore_height w β ζ g i M
      (hw i) (hβ i) (hζ i))

end FairDivision.FE
