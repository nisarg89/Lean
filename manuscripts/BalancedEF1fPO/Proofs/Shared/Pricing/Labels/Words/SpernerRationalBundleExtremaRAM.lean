import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceMinRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceMaxRAM
import ArithmeticPrograms.Rational.RamStoredRationalFrame
import Lax109476Proofs.RamScalarCopy
import Mathlib.Tactic

/-!
# Reusable costed rational extrema for FE bundle scans

A current item valuation is in the right fraction registers. The
commands update a named, reduced minimum or maximum accumulator using
the existing exact rational comparators.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRationalBundleExtremaRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization.RamStoredRationalFrame
open FairDivision.FE.Hardness
open FairDivision.FE.Hardness.ThresholdMarketScale

def updateMinimum : Com :=
  .seq (readLeft "res.min")
    (.seq HZPriceMinRAM.minimumStep
      (Lax109476Proofs.RamScalarCopy.copy "left" "res.min"))

def updateMaximum : Com :=
  .seq (readLeft "res.max")
    (.seq HZPriceMaxRAM.maximumStep
      (Lax109476Proofs.RamScalarCopy.copy "left" "res.max"))

theorem updateMinimum_spec
    (B M : ℕ) (a b : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (ha : Height a M) (hb : Height b M) :
    Spec B
      (fun σ => Value "res.min" a σ ∧ RightValue b σ)
      updateMinimum
      (fun _ τ => Value "res.min" (min a b) τ)
      72 := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ ⟨hacc, hright⟩
  obtain ⟨υ, hread, hleft⟩ :=
    (readLeft_spec B "res.min" a h1
      (ha.1.trans_lt hMB) (ha.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])) σ hacc
  have hrightυ : Value "right" b υ := by
    have hframe : RightValue b υ := by
      simpa only [RightValue,
        hread.frame_var "right.s" (by decide),
        hread.frame_var "right.n" (by decide),
        hread.frame_var "right.d" (by decide)] using hright
    simpa [Value, RightValue] using hframe
  have hleftυ : Value "left" a υ := by
    simpa [Value, LeftValue] using hleft
  obtain ⟨θ, hminRun, hminLeft, _⟩ :=
    (HZPriceMinRAM.minimumStep_spec B M a b hB ha hb)
      υ ⟨hleftυ, hrightυ⟩
  have hminHeight : Height (min a b) M :=
    height_min a b M ha hb
  obtain ⟨τ, hcopy, hminτ⟩ :=
    (Lax109476Proofs.RamScalarCopy.copy_spec
      B "left" "res.min" (min a b) h1
      (hminHeight.1.trans_lt hMB)
      (hminHeight.2.trans_lt hMB) (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])) θ hminLeft
  have hrun : Run B updateMinimum σ τ 72 := by
    simpa [updateMinimum] using
      (hread.seq (hminRun.seq hcopy)).mono (by omega)
  exact ⟨τ, hrun, hminτ⟩

theorem updateMaximum_spec
    (B M : ℕ) (a b : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (ha : Height a M) (hb : Height b M) :
    Spec B
      (fun σ => Value "res.max" a σ ∧ RightValue b σ)
      updateMaximum
      (fun _ τ => Value "res.max" (max a b) τ)
      72 := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ ⟨hacc, hright⟩
  obtain ⟨υ, hread, hleft⟩ :=
    (readLeft_spec B "res.max" a h1
      (ha.1.trans_lt hMB) (ha.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])) σ hacc
  have hrightυ : Value "right" b υ := by
    have hframe : RightValue b υ := by
      simpa only [RightValue,
        hread.frame_var "right.s" (by decide),
        hread.frame_var "right.n" (by decide),
        hread.frame_var "right.d" (by decide)] using hright
    simpa [Value, RightValue] using hframe
  have hleftυ : Value "left" a υ := by
    simpa [Value, LeftValue] using hleft
  obtain ⟨θ, hmaxRun, hmaxLeft, _⟩ :=
    (HZPriceMaxRAM.maximumStep_spec B M a b hB ha hb)
      υ ⟨hleftυ, hrightυ⟩
  have hmaxHeight : Height (max a b) M :=
    height_max a b M ha hb
  obtain ⟨τ, hcopy, hmaxτ⟩ :=
    (Lax109476Proofs.RamScalarCopy.copy_spec
      B "left" "res.max" (max a b) h1
      (hmaxHeight.1.trans_lt hMB)
      (hmaxHeight.2.trans_lt hMB) (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes])) θ hmaxLeft
  have hrun : Run B updateMaximum σ τ 72 := by
    simpa [updateMaximum] using
      (hread.seq (hmaxRun.seq hcopy)).mono (by omega)
  exact ⟨τ, hrun, hmaxτ⟩

end FairDivision.FE.SpernerRationalBundleExtremaRAM
