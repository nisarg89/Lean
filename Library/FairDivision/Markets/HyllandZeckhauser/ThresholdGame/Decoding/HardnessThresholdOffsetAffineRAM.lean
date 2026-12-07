import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceBlockScanBridge
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities
import Lax109476Proofs.RamRationalScalars

/-!
# Exact rational affine normalization after the high-price scan

For the concrete FE scale, the upper-minus-lower price gap is `1/(2k)`.
The manuscript's normalized coordinate is therefore `(P-L)*(2k)` before
unit clipping. The fixed IMP+ command below reads the preloaded lower
endpoint and integer scale, subtracts and multiplies using Lax's verified
exact-rational routines, and returns the full rational result register.
The endpoint registers are read-only.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds

/-- The decoder's rational division is multiplication by the positive
integer `2k` in the concrete market. -/
theorem decodeThresholdOffsetRat_eq_affine
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.decodeThresholdOffsetRat G hG p v =
      clipUnitRat
        ((s.highGroupMinimumPriceOffsetRat G hG p v -
          s.lowerEndpoint) * (2 * (s.k : ℚ))) := by
  have hk : (2 * (s.k : ℚ)) ≠ 0 := by
    have hkpos : (0 : ℚ) < s.k := by
      exact_mod_cast (lt_of_lt_of_le
        (by decide : 0 < 28032) s.k_lower)
    positivity
  simp only [decodeThresholdOffsetRat, s.endpointGap_eq]
  congr 1
  field_simp [hk]

/-- Register-value predicates survive a command which does not write the
three registers of the named rational. -/
theorem value_frame {B N : ℕ} {c : Com}
    {σ τ : Env} {name : String} {q : ℚ}
    (hr : Run B c σ τ N)
    (hs : name ++ ".s" ∉ c.wvars)
    (hn : name ++ ".n" ∉ c.wvars)
    (hd : name ++ ".d" ∉ c.wvars)
    (h : Value name q σ) : Value name q τ := by
  unfold Value at h ⊢
  simpa only [hr.frame_var (name ++ ".s") hs,
    hr.frame_var (name ++ ".n") hn,
    hr.frame_var (name ++ ".d") hd] using h

/-- The machine code starts with the scanned minimum in `left`, then
subtracts the preloaded lower endpoint and multiplies by the preloaded
positive integer `2k`. -/
def affineFromMinimum : Com :=
  .seq (readRight "threshold.lower")
    (.seq subtractFraction
      (.seq resultToLeft
        (.seq (readRight "threshold.scale")
          multiplyFraction)))

/-- Exact arithmetic and instruction bound for one decoded coordinate
before the fixed `[0,1]` clipping. `M` bounds the minimum, lower endpoint,
and scale. The intermediate difference has height `2M²`. -/
theorem affineFromMinimum_spec
    (B M : ℕ) (P L K : ℚ)
    (hM : 1 ≤ M)
    (hB₀ : 2 * M ^ 2 + 3 < B)
    (hB₁ : 2 * (2 * M * M) ^ 2 + 3 < B)
    (hP : Height P M) (hL : Height L M)
    (hK : Height K M) :
    Spec B
      (fun σ =>
        Value "left" P σ ∧
        Value "threshold.lower" L σ ∧
        Value "threshold.scale" K σ)
      affineFromMinimum
      (fun _ τ => FractionOutput ((P - L) * K) τ)
      (72 * M.size + 72 * (2 * M * M).size + 182) := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  have hS : M ≤ 2 * M * M := by nlinarith
  have hsub : Height (P - L) (2 * M * M) := by
    simpa [pow_two] using height_sub P L M M hP hL
  have hKlarge : Height K (2 * M * M) :=
    height_mono K hK hS
  intro σ ⟨hleft, hlower, hscale⟩
  obtain ⟨υ, hreadLower, hrightLower⟩ :=
    readRight_spec B "threshold.lower" L h1
      (hL.1.trans_lt hMB) (hL.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]) σ hlower
  have hleftυ : LeftValue P υ := by
    have hv : Value "left" P υ :=
      value_frame hreadLower (by decide)
        (by decide) (by decide) hleft
    simpa [Value, LeftValue] using hv
  have hscaleυ : Value "threshold.scale" K υ :=
    value_frame hreadLower (by decide)
      (by decide) (by decide) hscale
  obtain ⟨θ, hsubtract, hresultSub⟩ :=
    subtract_spec B M P L hB₀ hP hL
      υ ⟨hleftυ, hrightLower⟩
  have hscaleθ : Value "threshold.scale" K θ :=
    value_frame hsubtract (by decide)
      (by decide) (by decide) hscaleυ
  obtain ⟨ξ, hcopy, hleftSub⟩ :=
    resultToLeft_spec B (P - L) h1
      (hsub.1.trans_lt (by nlinarith : 2 * M * M < B))
      (hsub.2.trans_lt (by nlinarith : 2 * M * M < B))
      θ hresultSub
  have hscaleξ : Value "threshold.scale" K ξ :=
    value_frame hcopy (by decide)
      (by decide) (by decide) hscaleθ
  have hleftValue : Value "left" (P - L) ξ := by
    simpa [Value, LeftValue] using hleftSub
  obtain ⟨ρ, hreadScale, hrightScale⟩ :=
    readRight_spec B "threshold.scale" K h1
      (hK.1.trans_lt hMB) (hK.2.trans_lt hMB)
      (by simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]) ξ hscaleξ
  have hleftρ : LeftValue (P - L) ρ := by
    have hv : Value "left" (P - L) ρ :=
      value_frame hreadScale (by decide)
        (by decide) (by decide) hleftValue
    simpa [Value, LeftValue] using hv
  obtain ⟨τ, hmultiply, hresult⟩ :=
    multiply_spec B (2 * M * M) (P - L) K
      hB₁ hsub hKlarge ρ ⟨hleftρ, hrightScale⟩
  have hrun : Run B affineFromMinimum σ τ
      (72 * M.size + 72 * (2 * M * M).size + 182) := by
    simpa only [affineFromMinimum] using
      (hreadLower.seq
        (hsubtract.seq
          (hcopy.seq
            (hreadScale.seq hmultiply)))).mono
              (K' := 72 * M.size + 72 * (2 * M * M).size + 182) (by omega)
  exact ⟨τ, hrun, hresult⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
