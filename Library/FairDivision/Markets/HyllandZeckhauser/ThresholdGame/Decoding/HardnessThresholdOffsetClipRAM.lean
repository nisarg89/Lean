import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetAffineRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceMaxRAM
import Lax109476Proofs.RamScalarCopy

/-!
# Costed unit clipping and result-register transfer

The exact affine price coordinate is clipped by two rational comparisons:
first `min(q,1)`, then `max(0,...)`. The command copies the resulting
reduced rational back to `rat`, which is the input convention of the FE
rational-entry writer. The zero and one registers are preloaded constants.

-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

/-- Return `clipUnitRat q` in ordinary arithmetic result registers. -/
def clipResultToFraction : Com :=
  .seq Lax109476Proofs.RamFractionInterface.resultToLeft
    (.seq (readRight "threshold.one")
      (.seq HZPriceMinRAM.minimumStep
        (.seq (readRight "threshold.zero")
          (.seq HZPriceMaxRAM.maximumStep
            (Lax109476Proofs.RamScalarCopy.copy
              "left" "rat")))))

/-- Unit clipping takes two exact comparisons and at most two conditional
copies, plus fixed register transfers. -/
theorem clipResultToFraction_spec
    (B M : ℕ) (q : ℚ)
    (hM : 1 ≤ M)
    (hB : 2 * M ^ 2 + 3 < B)
    (hq : Height q M) :
    Spec B
      (fun σ => FractionOutput q σ ∧
        Value "threshold.zero" 0 σ ∧
        Value "threshold.one" 1 σ)
      clipResultToFraction
      (fun _ τ => FractionOutput (clipUnitRat q) τ)
      144 := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  have hzero : Height (0 : ℚ) M :=
    height_mono 0 height_zero hM
  have hone : Height (1 : ℚ) M :=
    height_nat 1 M hM hM
  intro σ ⟨hresult, hzeroσ, honeσ⟩
  obtain ⟨υ, hleftRun, hleftValue⟩ :=
    Lax109476Proofs.RamFractionInterface.resultToLeft_spec
      B q h1 (hq.1.trans_lt hMB) (hq.2.trans_lt hMB)
      σ hresult
  have hleftυ : Value "left" q υ := by
    simpa [Value,
      Lax109476Proofs.RamFractionInterface.LeftValue]
      using hleftValue
  have hzeroυ : Value "threshold.zero" 0 υ :=
    value_frame hleftRun (by decide) (by decide)
      (by decide) hzeroσ
  have honeυ : Value "threshold.one" 1 υ :=
    value_frame hleftRun (by decide) (by decide)
      (by decide) honeσ
  obtain ⟨θ, hreadOne, hrightOne⟩ :=
    readRight_spec B "threshold.one" 1 h1
      (hone.1.trans_lt hMB) (hone.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint,Lax109476Proofs.RamCopy.suffixes]) υ honeυ
  have hleftθ : Value "left" q θ :=
    value_frame hreadOne (by decide) (by decide)
      (by decide) hleftυ
  have hzeroθ : Value "threshold.zero" 0 θ :=
    value_frame hreadOne (by decide) (by decide)
      (by decide) hzeroυ
  have hrightθ : Value "right" (1 : ℚ) θ := by
    simpa [Value,
      Lax109476Proofs.RamFractionInterface.RightValue]
      using hrightOne
  obtain ⟨ξ, hmin, hleftMin, _⟩ :=
    HZPriceMinRAM.minimumStep_spec B M q 1
      hB hq hone θ ⟨hleftθ, hrightθ⟩
  have hzeroξ : Value "threshold.zero" 0 ξ :=
    value_frame hmin (by decide) (by decide)
      (by decide) hzeroθ
  have hminHeight : Height (min q (1 : ℚ)) M :=
    height_min q 1 M hq hone
  obtain ⟨ρ, hreadZero, hrightZero⟩ :=
    readRight_spec B "threshold.zero" 0 h1
      (hzero.1.trans_lt hMB) (hzero.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint,Lax109476Proofs.RamCopy.suffixes]) ξ hzeroξ
  have hleftρ : Value "left" (min q (1 : ℚ)) ρ :=
    value_frame hreadZero (by decide) (by decide)
      (by decide) hleftMin
  have hrightρ : Value "right" (0 : ℚ) ρ := by
    simpa [Value,
      Lax109476Proofs.RamFractionInterface.RightValue]
      using hrightZero
  obtain ⟨φ, hmax, hleftMax, _⟩ :=
    HZPriceMaxRAM.maximumStep_spec B M
      (min q 1) 0 hB hminHeight hzero
      ρ ⟨hleftρ, hrightρ⟩
  have hclipped :
      max (min q (1 : ℚ)) 0 = clipUnitRat q := by
    simp [clipUnitRat, max_comm, min_comm]
  have hclipHeight : Height (clipUnitRat q) M := by
    rw [← hclipped]
    exact height_max (min q 1) 0 M hminHeight hzero
  have hleftClip : Value "left" (clipUnitRat q) φ := by
    simpa only [hclipped] using hleftMax
  obtain ⟨τ, hcopy, hrat⟩ :=
    Lax109476Proofs.RamScalarCopy.copy_spec B
      "left" "rat" (clipUnitRat q) h1
      (hclipHeight.1.trans_lt hMB)
      (hclipHeight.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint,Lax109476Proofs.RamCopy.suffixes]) φ hleftClip
  have hresultτ : FractionOutput (clipUnitRat q) τ := by
    simpa [Value, FractionOutput] using hrat
  have hrun : Run B clipResultToFraction σ τ 144 := by
    simpa only [clipResultToFraction] using
      hleftRun.seq
        (hreadOne.seq
          (hmin.seq
            (hreadZero.seq
              (hmax.seq hcopy))))
  exact ⟨τ, hrun, hresultτ⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
