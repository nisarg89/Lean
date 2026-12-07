import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreCompareRAM
import Mathlib.Tactic

/-!
# Four-instruction recipient-flag accumulator

The exact rational comparator leaves a zero/one `cmp.le` register.
This fixed IMP+ assignment multiplies it into the current zero/one
recipient flag. Hence a single failed challenger permanently rules out
that proposed recipient, while exact ties preserve it. The input score
loads and n-challenger loop are separate.


-/

set_option autoImplicit false

namespace FairDivision.FE.ComparisonRecipientFlagAccumulatorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- One fixed instruction tree, independent of the number of agents
and items. -/
def accumulateFlag : Com :=
  .assign "recipient.flag"
    (.mul (.var "recipient.flag") (.var "cmp.le"))

/-- If both incoming flags are Boolean, the accumulated flag is their
conjunction. The instruction bound includes the two register reads,
one multiplication, and the assignment. -/
theorem accumulateFlag_spec (B b c : ℕ)
    (hB : 1 < B) (hb : b ≤ 1) (hc : c ≤ 1) :
    Spec B
      (fun σ => σ.vars "recipient.flag" = b ∧
        σ.vars "cmp.le" = c)
      accumulateFlag
      (fun _ τ => τ.vars "recipient.flag" = b * c ∧
        τ.vars "cmp.le" = c ∧
        τ.vars "recipient.flag" ≤ 1)
      4 := by
  intro σ hσ
  obtain ⟨hbreg, hcreg⟩ := hσ
  have hbB : b < B := by omega
  have hcB : c < B := by omega
  have hprodLe : b * c ≤ 1 := by
    simpa using Nat.mul_le_mul hb hc
  have hprodB : b * c < B := lt_of_le_of_lt hprodLe hB
  have hmul :
      (Expr.mul (.var "recipient.flag")
        (.var "cmp.le")).evalB B σ = some (b * c) := by
    simpa only [hbreg, hcreg, Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalB_var (B := B) (σ := σ)
          (x := "recipient.flag")
          (by simpa only [hbreg] using hbB))
        (evalB_var (B := B) (σ := σ)
          (x := "cmp.le")
          (by simpa only [hcreg] using hcB))
        (by simpa only [Bop.apply_mul, hbreg, hcreg] using hprodB))
  let τ := σ.setVar "recipient.flag" (b * c)
  have hrun : Run B accumulateFlag σ τ 4 := by
    simpa [accumulateFlag, τ, Expr.size] using
      Run.assign hmul
  refine ⟨τ, hrun, ?_, ?_, ?_⟩
  · simp [τ]
  · simpa [τ] using hcreg
  · simpa [τ] using hprodLe

/-- The numeric product of two Boolean flags is the Boolean
conjunction used by the pure recipient scan. -/
theorem flagProduct_eq_one_iff
    (b c : ℕ) (hb : b ≤ 1) (hc : c ≤ 1) :
    b * c = 1 ↔ b = 1 ∧ c = 1 := by
  interval_cases b <;> interval_cases c <;> simp

/-- The prepared rational scores and the current recipient bit are
updated by one fixed comparator-plus-accumulator program. -/
def compareAndAccumulate : Com :=
  .seq Lax109476Proofs.RamComparison.compareFraction
    accumulateFlag

/-- The complete prepared-score leaf costs forty-four IMP+ instructions.
The output bit is one exactly when it was one before and the challenger
score does not exceed the proposed recipient's score. -/
theorem compareAndAccumulate_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m)
    (j i : Fin n) (B M b : ℕ)
    (hB : 2 * (2 * M ^ 3) ^ 2 + 3 < B)
    (hb : b ≤ 1)
    (hw : ∀ a : Fin n,
      Lax109476Proofs.RationalArithmeticBounds.Height (w a g) M)
    (hβ : ∀ a : Fin n,
      Lax109476Proofs.RationalArithmeticBounds.Height (β a) M)
    (hζ : ∀ a : Fin n,
      Lax109476Proofs.RationalArithmeticBounds.Height (ζ a) M) :
    Spec B
      (fun σ =>
        Lax109476Proofs.RamFractionInterface.LeftValue
          (comparisonFaceAdjustedScore w β ζ g j) σ ∧
        Lax109476Proofs.RamFractionInterface.RightValue
          (comparisonFaceAdjustedScore w β ζ g i) σ ∧
        σ.vars "recipient.flag" = b)
      compareAndAccumulate
      (fun _ υ => υ.vars "recipient.flag" ≤ 1 ∧
        (υ.vars "recipient.flag" = 1 ↔
          b = 1 ∧
            comparisonFaceAdjustedScore w β ζ g j ≤
              comparisonFaceAdjustedScore w β ζ g i))
      44 := by
  intro σ hσ
  obtain ⟨hLeft, hRight, hFlag⟩ := hσ
  obtain ⟨τ, hCmpRun, hCmpBound, hCmpIff⟩ :=
    comparisonFaceAdjustedScore_compare_spec
      w β ζ g j i B M hB hw hβ hζ
      σ ⟨hLeft, hRight⟩
  have hFlagτ : τ.vars "recipient.flag" = b := by
    have hFrame := hCmpRun.frame_var "recipient.flag" (by decide)
    exact hFrame.trans hFlag
  have hOneB : 1 < B := by nlinarith
  obtain ⟨υ, hAccRun, hNewFlag, hCmpRetained, hNewBound⟩ :=
    accumulateFlag_spec B b (τ.vars "cmp.le")
      hOneB hb hCmpBound τ ⟨hFlagτ, rfl⟩
  refine ⟨υ, ?_, hNewBound, ?_⟩
  · simpa [compareAndAccumulate] using
      (hCmpRun.seq hAccRun)
  · constructor
    · intro hOne
      have hProduct : b * τ.vars "cmp.le" = 1 := by
        simpa [hNewFlag] using hOne
      obtain ⟨hbOne, hcOne⟩ :=
        (flagProduct_eq_one_iff b (τ.vars "cmp.le")
          hb hCmpBound).mp hProduct
      exact ⟨hbOne, hCmpIff.mp hcOne⟩
    · rintro ⟨hbOne, hLe⟩
      have hcOne := hCmpIff.mpr hLe
      have hProduct : b * τ.vars "cmp.le" = 1 :=
        (flagProduct_eq_one_iff b (τ.vars "cmp.le")
          hb hCmpBound).mpr ⟨hbOne, hcOne⟩
      simpa [hNewFlag] using hProduct

end FairDivision.FE.ComparisonRecipientFlagAccumulatorRAM
