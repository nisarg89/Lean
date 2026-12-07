import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedArraysFromSourceWordRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCanonicalSourceTagsRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalArrayWorkspaceRAM
import Mathlib.Tactic

/-!
# Public source word to the shared expanded-market arrays

The source rational parser and the numeric copied-market backend are
composed once. The result supplies identical finite arrays to the
goods and chores public writers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedCanonicalArraysFromWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open ExpandedPhysicalArrayContract

/-- Cost of the fixed public-source rational parser and tag scan. -/
def canonicalSourceTagCost {n : ℕ}
    (u : Fin n → Fin n → ℚ) : ℕ :=
  ((((1 + FairDivision.FE.SpernerRawGridDimensionHeadersRAM.headerCost n + 2 +
      FairDivision.FE.SpernerRawGridDimensionHeadersRAM.headerCost n + 2) +
      (24 * n.size + 100) + 4) +
      (33 * (n * n) + 18) +
      ((136 * (FairDivision.FE.rationalTableBits u).length +
        143) * (n * n) + 6)) +
    (11 * (n * n) + 6)) +
    (38 * (n * n) + 6) + 2

/-- Read and classify the source, then fill both physical arrays. -/
def buildArraysFromCanonicalSource : Com :=
  .seq ExpandedCanonicalSourceTagsRAM.readCanonicalSourceTagArray
    ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays

set_option maxHeartbeats 2400000 in
/-- The framed source word determines the exact arrays and writer
parameters for the copied goods and chores instances. -/
theorem buildArraysFromCanonicalSource_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (u : Fin n → Fin n → ℚ)
    (hu : ∀ i h,
      u i h = 0 ∨ u i h = 1 / 2 ∨ u i h = 1)
    (B : ℕ)
    (hN : 2 ^ (Nat.size n + 1) < B)
    (hB : 2 < B) (hnB : n < B)
    (hbodyB : (FairDivision.FE.rationalInstanceBits u).length < B)
    (hnWidthB : n.size < B)
    (hnHeaderB : 2 * n.size + 1 < B)
    (hheadersB : 2 * (2 * n.size + 1) < B)
    (hcountB : n * n < B)
    (htableB : (FairDivision.FE.rationalTableBits u).length < B)
    (hTableWord :
      2 ^ ((FairDivision.FE.rationalTableBits u).length + 1) < B)
    (hAB : expandedAgentCount n k T < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (hQB : Q < B) (hdB : d < B)
    (hkB : k < B) (hTB : T < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hinterCountB : n * (2 * T - 1) < B)
    (huniversalB : universalGoodCount n k d < B)
    (hgoodLimitB : n * k +
      universalGoodCount n k d < B)
    (hfourTB : 4 * T + 3 < B) :
    let A := expandedAgentCount n k T
    let M := A * Q
    let N := A * M
    Spec B
      (fun σ =>
        (σ.arrs "fe.v.s").length = n * n ∧
        (σ.arrs "fe.v.n").length = n * n ∧
        (σ.arrs "fe.v.d").length = n * n ∧
        (σ.arrs "source.tags").length = n * n ∧
        (σ.arrs "copy.tags").length = N ∧
        (σ.arrs "copy.rows").length = N ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.d" = d ∧
        σ.vars "copy.Q" = Q ∧
        σ.inp = (FairDivision.FE.rationalInstanceBits u).length ::
          bitWords (FairDivision.FE.rationalInstanceBits u) ∧
        σ.InpBounded B)
      buildArraysFromCanonicalSource
      (fun σ τ =>
        τ.arrs "copy.tags" =
          numericCopiedTags (k := k) (T := T)
            (d := d) (Q := Q) hT u ∧
        τ.arrs "copy.rows" =
          numericCopiedRows (n := n) (k := k) (d := d)
            (Q := Q) hT ∧
        τ.vars "copy.T" = T ∧
        τ.vars "copy.count" = N ∧
        τ.vars "table.rows" = A ∧
        τ.vars "table.cols" = M ∧
        τ.out = σ.out)
      (canonicalSourceTagCost u + 172 * N + 62) := by
  dsimp
  intro σ ⟨hs, hn, hd, hsourceLen,
    htagsLen, hrowsLen, hkreg, hTreg,
    hdreg, hQreg, hinp, hbounded⟩
  let A := expandedAgentCount n k T
  let M := A * Q
  let N := A * M
  obtain ⟨υ, hsourceRun, hsourceTags, hnυ,
    _, _, _, houtυ⟩ :=
    (ExpandedCanonicalSourceTagsRAM.readCanonicalSourceTagArray_spec
      B u hu hN hB hnB hbodyB
      hnWidthB hnHeaderB hheadersB hcountB
      htableB hTableWord)
      σ ⟨hs, hn, hd, hsourceLen, hinp, hbounded⟩
  have htagsLenυ : (υ.arrs "copy.tags").length = N := by
    rw [hsourceRun.frame_arr "copy.tags" (by decide)]
    exact htagsLen
  have hrowsLenυ : (υ.arrs "copy.rows").length = N := by
    rw [hsourceRun.frame_arr "copy.rows" (by decide)]
    exact hrowsLen
  have hkυ : υ.vars "copy.k" = k := by
    rw [hsourceRun.frame_var "copy.k" (by decide)]
    exact hkreg
  have hTυ : υ.vars "copy.T" = T := by
    rw [hsourceRun.frame_var "copy.T" (by decide)]
    exact hTreg
  have hdυ : υ.vars "copy.d" = d := by
    rw [hsourceRun.frame_var "copy.d" (by decide)]
    exact hdreg
  have hQυ : υ.vars "copy.Q" = Q := by
    rw [hsourceRun.frame_var "copy.Q" (by decide)]
    exact hQreg
  obtain ⟨τ, hworkspace, htagsτ, hrowsτ,
    hTτ, hcountτ, htableRowsτ,
    htableColsτ, houtτ⟩ :=
    (ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays_spec
      hT hk hQ u B hB hAB hMB hNB hQB hdB
      hnB hkB hTB hcountB horiginalsB
      htwiceB hinterpLenB hinterCountB
      huniversalB hgoodLimitB hfourTB)
      υ ⟨hsourceTags, htagsLenυ, hrowsLenυ,
        hnυ, hkυ, hTυ, hdυ, hQυ⟩
  refine ⟨τ, ?_, htagsτ, hrowsτ,
    hTτ, hcountτ, htableRowsτ,
    htableColsτ, houtτ.trans houtυ⟩
  simpa [buildArraysFromCanonicalSource, canonicalSourceTagCost,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    hsourceRun.seq hworkspace

end ExpandedCanonicalArraysFromWordRAM
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.ExpandedCanonicalFixedGapFiniteTM2

open LiteralBitEmitterRAM

/-- Only the source's stated three-value promise is an erased field. -/
structure Input where
  n : ℕ
  values : Fin n → Fin n → ℚ
  promise : ∀ i g, values i g = 0 ∨ values i g = 1 / 2 ∨ values i g = 1

def inputBits (a : Input) : List Bool := FairDivision.FE.rationalInstanceBits a.values

def inputWords (a : Input) : List ℕ := bitWords (inputBits a)

end FairDivision.FE.Hardness.ExpandedCanonicalFixedGapFiniteTM2

namespace FairDivision.FE.Hardness.ExpandedCanonicalFixedPolynomialRAM

open ExpandedCanonicalArraysFromWordRAM ExpandedArraysFromSourceWordRAM

/-- The direct reader omits one outer header, so its source cost is no
larger than the streaming parser's already bounded cost. -/
theorem canonicalSourceTagCost_le_sourceTagCost
    {n : ℕ} (u : Fin n → Fin n → ℚ) :
    canonicalSourceTagCost u ≤ sourceTagCost u := by
  dsimp [canonicalSourceTagCost, sourceTagCost]
  omega

end FairDivision.FE.Hardness.ExpandedCanonicalFixedPolynomialRAM
