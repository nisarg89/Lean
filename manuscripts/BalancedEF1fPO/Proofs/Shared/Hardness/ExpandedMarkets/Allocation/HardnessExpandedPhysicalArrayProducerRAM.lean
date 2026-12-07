import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryArrayLoopRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedRowArrayLoopRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalArrayContract
import Mathlib.Tactic

/-!
# Shared physical array producer for expanded goods and chores

Two fixed scans fill the finite category array and the common-grid row
array from the same represented source tags. Both public instance
writers then consume these arrays without duplicating either scan.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedPhysicalArrayProducerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open ExpandedPhysicalArrayContract

/-- The one shared array-building program. -/
def buildPhysicalArrays : Com :=
  .seq ExpandedCategoryArrayLoopRAM.buildCategoryArray
    ExpandedRowArrayLoopRAM.buildRowArray

/-- The numerical producer fills precisely the two arrays consumed by
both public copied-market writers. -/
theorem buildPhysicalArrays_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (u : Fin n → Fin n → ℚ)
    (B : ℕ)
    (hAB : expandedAgentCount n k T < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (hQB : Q < B)
    (hnB : n < B) (hkB : k < B)
    (hTB : T < B) (hcountB : n * n < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hgoodLimitB :
      n * k + universalGoodCount n k d < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hfourTB : 4 * T + 3 < B) :
    let A := expandedAgentCount n k T
    let M := A * Q
    let N := A * M
    Spec B
      (fun σ =>
        σ.arrs "source.tags" = rationalSourceTagArray u ∧
        σ.arrs "copy.tags" = List.replicate N 0 ∧
        σ.arrs "copy.rows" = List.replicate N 0 ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.Q" = Q ∧
        σ.vars "table.rows" = A ∧
        σ.vars "table.cols" = M ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.goodLimit" =
          n * k + universalGoodCount n k d ∧
        σ.vars "copy.interpLen" = 2 * T - 1 ∧
        σ.vars "copy.count" = N)
      buildPhysicalArrays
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
      (150 * N + 14) := by
  dsimp
  intro σ ⟨hsource, htags, hrows,
    hnreg, hkreg, hTreg, hQreg,
    htableRows, htableCols,
    horiginals, htwice, hgoodLimit,
    hinterpLen, hcount⟩
  let A := expandedAgentCount n k T
  let M := A * Q
  let N := A * M
  let sourceTag : Fin n → Fin n → ℕ :=
    fun i h => expandedEntryCategory (u i h)
  have hsourceArray : σ.arrs "source.tags" =
      sourceTagArrayWords sourceTag := by
    simpa [rationalSourceTagArray, sourceTag] using hsource
  obtain ⟨υ, hcategoryRun, hsourceυ,
    htagsυ, _, houtυ⟩ :=
    (ExpandedCategoryArrayLoopRAM.buildCategoryArray_spec
      hT hk hQ sourceTag
      (fun i h => expandedEntryCategory_le_two (u i h))
      B hAB hMB hNB hQB hnB hkB hTB hcountB
      horiginalsB htwiceB hgoodLimitB
      hinterpLenB (by omega))
      σ ⟨hsourceArray, htags, hnreg, hkreg,
        hTreg, hQreg, htableCols,
        horiginals, htwice, hgoodLimit,
        hinterpLen, hcount⟩
  have hrowsυ : υ.arrs "copy.rows" =
      List.replicate N 0 := by
    rw [hcategoryRun.frame_arr "copy.rows" (by decide)]
    exact hrows
  have hυn : υ.vars "copy.n" = n := by
    rw [hcategoryRun.frame_var "copy.n" (by decide)]
    exact hnreg
  have hυk : υ.vars "copy.k" = k := by
    rw [hcategoryRun.frame_var "copy.k" (by decide)]
    exact hkreg
  have hυT : υ.vars "copy.T" = T := by
    rw [hcategoryRun.frame_var "copy.T" (by decide)]
    exact hTreg
  have hυQ : υ.vars "copy.Q" = Q := by
    rw [hcategoryRun.frame_var "copy.Q" (by decide)]
    exact hQreg
  have hυCols : υ.vars "table.cols" = M := by
    rw [hcategoryRun.frame_var "table.cols" (by decide)]
    exact htableCols
  have hυOriginals : υ.vars "copy.originals" = n * k := by
    rw [hcategoryRun.frame_var "copy.originals" (by decide)]
    exact horiginals
  have hυTwice : υ.vars "copy.twice" = 2 * (n * k) := by
    rw [hcategoryRun.frame_var "copy.twice" (by decide)]
    exact htwice
  have hυLen : υ.vars "copy.interpLen" = 2 * T - 1 := by
    rw [hcategoryRun.frame_var "copy.interpLen" (by decide)]
    exact hinterpLen
  have hυCount : υ.vars "copy.count" = N := by
    rw [hcategoryRun.frame_var "copy.count" (by decide)]
    exact hcount
  obtain ⟨τ, hrowRun, hrowsτ, _, houtτ⟩ :=
    (ExpandedRowArrayLoopRAM.buildRowArray_spec
      hT B hAB hMB hNB hQB hnB hkB hTB
      horiginalsB htwiceB hinterpLenB hfourTB)
      υ ⟨hrowsυ, hυn, hυk, hυT,
        hυQ, hυCols, hυOriginals, hυTwice,
        hυLen, hυCount⟩
  have htagsτ : τ.arrs "copy.tags" =
      numericCopiedTags (k := k) (T := T)
        (d := d) (Q := Q) hT u := by
    rw [hrowRun.frame_arr "copy.tags" (by decide)]
    simpa [numericCopiedTags, sourceTag,
      rationalSourceTagArray] using htagsυ
  have hrowsPublic : τ.arrs "copy.rows" =
      numericCopiedRows (n := n) (k := k) (d := d)
        (Q := Q) hT := by
    simpa [numericCopiedRows,
      expandedPhysicalRowIndexList] using hrowsτ
  refine ⟨τ, ?_, htagsτ, hrowsPublic,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildPhysicalArrays
    apply (hcategoryRun.seq hrowRun).mono
    omega
  · rw [hrowRun.frame_var "copy.T" (by decide)]
    exact hυT
  · rw [hrowRun.frame_var "copy.count" (by decide)]
    exact hυCount
  · rw [hrowRun.frame_var "table.rows" (by decide),
      hcategoryRun.frame_var "table.rows" (by decide)]
    exact htableRows
  · rw [hrowRun.frame_var "table.cols" (by decide)]
    exact hυCols
  · exact houtτ.trans houtυ

end ExpandedPhysicalArrayProducerRAM
end FairDivision.FE.Hardness
