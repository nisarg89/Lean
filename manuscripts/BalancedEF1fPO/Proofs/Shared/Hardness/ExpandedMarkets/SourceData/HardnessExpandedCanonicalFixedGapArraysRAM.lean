import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedGapScaleRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCanonicalArraysFromWordRAM
import Mathlib.Tactic

/-!
# One fixed-gap source word to the physical copied-market arrays

The source parser determines `n`.  The fixed-gap scale program then
computes `d`, `T`, `k`, and `Q` from that `n`, before the common goods and
chores array backend runs.  The bound is selected from the actual
source word and all fixed arithmetic intermediates.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedCanonicalFixedGapArraysRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open ExpandedPhysicalArrayContract
open ExpandedCanonicalArraysFromWordRAM

/-- The same fixed program constructs the shared arrays for either
copied-market output language. -/
def prepareCanonicalFixedGapArrays (ζ : ℚ) : Com :=
  .seq ExpandedCanonicalSourceTagsRAM.readCanonicalSourceTagArray
    (.seq (ExpandedFixedGapScaleRAM.setupFixedGap ζ)
      ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays)

set_option maxHeartbeats 2400000 in
/-- Exact array production from a framed public square-source word.
All scale registers are computed by the program from the parsed size. -/
theorem prepareCanonicalFixedGapArrays_spec
    {n : ℕ} (ζ : ℚ)
    (u : Fin n → Fin n → ℚ)
    (hu : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1) :
    let d := expandedRationalDimension ζ
    let T := expandedRationalInterpolation ζ
    let C := expandedRationalCopyCoefficient ζ
    let k := expandedPolynomialCopyCount d T C n
    let A := expandedAgentCount n k T
    let Q := expandedFixedReplicationCount ζ n
    let M := A * Q
    let N := A * M
    let B := expandedFixedWordBound ζ u
    Spec B
      (fun σ =>
        (σ.arrs "fe.v.s").length = n * n ∧
        (σ.arrs "fe.v.n").length = n * n ∧
        (σ.arrs "fe.v.d").length = n * n ∧
        (σ.arrs "source.tags").length = n * n ∧
        (σ.arrs "copy.tags").length = N ∧
        (σ.arrs "copy.rows").length = N ∧
        σ.inp = (FairDivision.FE.rationalInstanceBits u).length ::
          bitWords (FairDivision.FE.rationalInstanceBits u) ∧
        σ.InpBounded B)
      (prepareCanonicalFixedGapArrays ζ)
      (fun σ τ =>
        τ.arrs "copy.tags" =
          numericCopiedTags (k := k) (T := T)
            (d := d) (Q := Q) (by
              dsimp [T, expandedRationalInterpolation]
              omega) u ∧
        τ.arrs "copy.rows" =
          numericCopiedRows (n := n) (k := k) (T := T) (d := d)
            (Q := Q) (by
              dsimp [T, expandedRationalInterpolation]
              omega) ∧
        τ.vars "copy.T" = T ∧
        τ.vars "copy.count" = N ∧
        τ.vars "table.rows" = A ∧
        τ.vars "table.cols" = M ∧
        τ.out = σ.out)
      (canonicalSourceTagCost u + 64 + 172 * N + 62) := by
  dsimp
  intro σ ⟨hs, hn, hd, hsourceLen,
    htagsLen, hrowsLen, hinp, hbounded⟩
  let d := expandedRationalDimension ζ
  let T := expandedRationalInterpolation ζ
  let C := expandedRationalCopyCoefficient ζ
  let k := expandedPolynomialCopyCount d T C n
  let A := expandedAgentCount n k T
  let Q := expandedFixedReplicationCount ζ n
  let M := A * Q
  let N := A * M
  let B := expandedFixedWordBound ζ u
  have hdpos : 0 < d := by
    dsimp [d, expandedRationalDimension]
    omega
  have hTpos : 0 < T := by
    dsimp [T, expandedRationalInterpolation]
    omega
  have hkpos : 0 < k := by
    dsimp [k, expandedPolynomialCopyCount]
    apply Nat.mul_pos hdpos
    omega
  have hQpos : 0 < Q := by
    dsimp [Q, expandedFixedReplicationCount,
      expandedFixedAgentCount]
    exact replicationCount_pos A
      (expandedRationalReplicationE ζ)
      (expandedRationalReplicationD ζ)
  rcases expandedFixedWordBound_guards ζ u with
    ⟨hnB, hdB, hTB, _, _, _, _, _, _,
      hinterpLenB, hinterCountB, _, _,
      hkB, _, hAB, _, _, _, hQB,
      hbodyB, htableB, hnWidthB,
      hnHeaderB, hheadersB, hcountB,
      _, hN, hTableWord,
      horiginalsB, htwiceB, huniversalB,
      hgoodLimitB, hMB, hNB,
      hfourTB, _⟩
  have hB : 2 < B :=
    expandedFixedWordBound_gt_two ζ u
  obtain ⟨υ, hread, hsourceTags, hnυ,
    _, _, _, houtυ⟩ :=
    (ExpandedCanonicalSourceTagsRAM.readCanonicalSourceTagArray_spec
      B u hu hN hB hnB hbodyB
      hnWidthB hnHeaderB hheadersB hcountB
      htableB hTableWord)
      σ ⟨hs, hn, hd, hsourceLen, hinp, hbounded⟩
  obtain ⟨θ, hscale, hdθ, hTθ, hkθ,
    hQθ, _, harrθ, _, houtθ⟩ :=
    (ExpandedFixedGapScaleRAM.setupFixedGap_spec ζ u)
      υ hnυ
  have hsourceθ : θ.arrs "source.tags" =
      rationalSourceTagArray u := by
    rw [harrθ]
    exact hsourceTags
  have htagsLenθ : (θ.arrs "copy.tags").length = N := by
    rw [harrθ, hread.frame_arr "copy.tags" (by decide)]
    exact htagsLen
  have hrowsLenθ : (θ.arrs "copy.rows").length = N := by
    rw [harrθ, hread.frame_arr "copy.rows" (by decide)]
    exact hrowsLen
  have hnθ : θ.vars "copy.n" = n := by
    rw [hscale.frame_var "copy.n" (by simp [ExpandedFixedGapScaleRAM.setupFixedGap, ExpandedFixedScaleRAM.setupFixedScales, Com.wvars])]
    exact hnυ
  obtain ⟨τ, hphysical, htagsτ, hrowsτ,
    hTτ, hcountτ, htableRowsτ,
    htableColsτ, houtτ⟩ :=
    (ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays_spec
      hTpos hkpos hQpos u B hB hAB hMB hNB
      hQB hdB hnB hkB hTB hcountB
      horiginalsB htwiceB hinterpLenB
      hinterCountB huniversalB hgoodLimitB
      hfourTB)
      θ ⟨hsourceθ, htagsLenθ, hrowsLenθ,
        hnθ, hkθ, hTθ, hdθ, hQθ⟩
  refine ⟨τ, ?_, htagsτ, hrowsτ,
    hTτ, hcountτ, htableRowsτ,
    htableColsτ, ?_⟩
  · let c := canonicalSourceTagCost u
    have run : Run B (prepareCanonicalFixedGapArrays ζ) σ τ (c + (64 + (172*N + 62))) :=
      hread.seq (hscale.seq hphysical)
    have eqCost : c + (64 + (172*N + 62)) = c + 64 + 172*N + 62 := by omega
    exact (congrArg (fun cost => Run B (prepareCanonicalFixedGapArrays ζ) σ τ cost) eqCost).mp run
  · exact houtτ.trans (houtθ.trans houtυ)

end ExpandedCanonicalFixedGapArraysRAM
end FairDivision.FE.Hardness
