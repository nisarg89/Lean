import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedWordBound
import Mathlib.Tactic

/-!
# Fixed rational-gap scale stage

For a fixed target gap `ζ`, the physical reduction embeds the five
rationally chosen natural constants in its syntax. The only varying
input to this stage is the parsed source-market size.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedFixedGapScaleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The source-independent scale program for one fixed gap. -/
def setupFixedGap (ζ : ℚ) : Com :=
  ExpandedFixedScaleRAM.setupFixedScales
    (expandedRationalDimension ζ)
    (expandedRationalInterpolation ζ)
    (expandedRationalCopyCoefficient ζ)
    (expandedRationalReplicationE ζ)
    (expandedRationalReplicationD ζ)

/-- The selected word bound suffices for the exact fixed-gap count
program, including every intermediate multiplication. -/
theorem setupFixedGap_spec
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ) :
    let d := expandedRationalDimension ζ
    let T := expandedRationalInterpolation ζ
    let C := expandedRationalCopyCoefficient ζ
    let k := expandedPolynomialCopyCount d T C n
    let A := expandedAgentCount n k T
    let Q := expandedFixedReplicationCount ζ n
    let B := expandedFixedWordBound ζ u
    Spec B
      (fun σ => σ.vars "copy.n" = n)
      (setupFixedGap ζ)
      (fun σ τ =>
        τ.vars "copy.d" = d ∧
        τ.vars "copy.T" = T ∧
        τ.vars "copy.k" = k ∧
        τ.vars "copy.Q" = Q ∧
        τ.vars "scale.A" = A ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
        τ.out = σ.out)
      64 := by
  dsimp
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let C := expandedRationalCopyCoefficient ζ
  let E := expandedRationalReplicationE ζ
  let D := expandedRationalReplicationD ζ
  let B := expandedFixedWordBound ζ u
  rcases expandedFixedWordBound_guards ζ u with
    ⟨hnB, hdB, hTB, hCB, hEB, hDB,
      hnplusB, hnsqB, htwiceTB,
      hinterpLenB, hinterpCountB,
      hcopyQuadB, hcopyInnerB,
      hkB, htwoCopiesB, hAB, hA2B,
      hrepCoreB, hEplusB, hQB, _⟩
  have hd : 0 < d := by
    dsimp [d, expandedRationalDimension]
    omega
  have hT : 0 < T := by
    dsimp [T, expandedRationalInterpolation]
    omega
  have honeB : 1 < B := by
    have htwo := expandedFixedWordBound_gt_two ζ u
    omega
  have htwoB : 2 < B :=
    expandedFixedWordBound_gt_two ζ u
  have hdoubleKB : 2 * expandedPolynomialCopyCount d T C n < B := by
    apply expandedFixedGuard_lt_bound ζ u
    simp [expandedFixedGuardWords, expandedFixedScalarGuardWords, d, T, C]
  have hspec := ExpandedFixedScaleRAM.setupFixedScales_exact
    B n d T C E D hd hT hnB hdB hTB hCB hEB hDB
    honeB htwoB hnplusB hnsqB htwiceTB
    hinterpLenB hinterpCountB hcopyQuadB
    hcopyInnerB hkB hdoubleKB htwoCopiesB hAB hA2B
    hrepCoreB hEplusB hQB
  simpa [setupFixedGap, d, T, C, E, D, B,
    expandedFixedReplicationCount,
    expandedFixedAgentCount] using hspec

end ExpandedFixedGapScaleRAM
end FairDivision.FE.Hardness
