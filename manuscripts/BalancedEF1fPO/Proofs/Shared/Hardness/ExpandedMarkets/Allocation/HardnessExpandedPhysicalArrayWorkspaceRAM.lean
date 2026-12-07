import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalCountSetupRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalArrayProducerRAM
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Initialize and fill both expanded-market physical arrays

The fixed count program computes the physical table size, two generic
zero-array loops preallocate the tag and row arrays, and the shared
finite-category producer fills them. This is the complete array-side
backend for either public goods or public chores word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedPhysicalArrayWorkspaceRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open ExpandedPhysicalArrayContract

/-- One fixed array backend, independent of the source-market size. -/
def preparePhysicalArrays : Com :=
  .seq ExpandedPhysicalCountSetupRAM.setupPhysicalCounts
    (.seq (.assign "vec.n" (.var "copy.count"))
      (.seq (Lax109476Proofs.RamZeroArray.fillConstant
          "copy.tags" 0)
        (.seq (Lax109476Proofs.RamZeroArray.fillConstant
            "copy.rows" 0)
          ExpandedPhysicalArrayProducerRAM.buildPhysicalArrays)))

/-- The preallocated physical arrays become precisely the semantic
copied-market category and row-index lists. -/
theorem preparePhysicalArrays_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (u : Fin n → Fin n → ℚ)
    (B : ℕ)
    (hB : 2 < B)
    (hAB : expandedAgentCount n k T < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (hQB : Q < B) (hdB : d < B)
    (hnB : n < B) (hkB : k < B)
    (hTB : T < B) (hcountB : n * n < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hinterCountB : n * (2 * T - 1) < B)
    (huniversalB : universalGoodCount n k d < B)
    (hgoodLimitB :
      n * k + universalGoodCount n k d < B)
    (hfourTB : 4 * T + 3 < B) :
    let A := expandedAgentCount n k T
    let M := A * Q
    let N := A * M
    Spec B
      (fun σ =>
        σ.arrs "source.tags" = rationalSourceTagArray u ∧
        (σ.arrs "copy.tags").length = N ∧
        (σ.arrs "copy.rows").length = N ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.d" = d ∧
        σ.vars "copy.Q" = Q)
      preparePhysicalArrays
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
      (172 * N + 62) := by
  dsimp
  intro σ ⟨hsource, htagsLen, hrowsLen,
    hnreg, hkreg, hTreg, hdreg, hQreg⟩
  let A := expandedAgentCount n k T
  let M := A * Q
  let N := A * M
  obtain ⟨υ, hsetup, horiginals, htwice,
    hinterpLen, htableRows, hgoodLimit,
    htableCols, hcount, hnυ, hkυ, hTυ,
    hQυ, harrSetup, houtSetup⟩ :=
    (ExpandedPhysicalCountSetupRAM.setupPhysicalCounts_spec
      B n k T d Q hT hB hnB hkB hTB hdB hQB
      horiginalsB htwiceB hinterpLenB
      hinterCountB hAB huniversalB
      hgoodLimitB hMB hNB)
      σ ⟨hnreg, hkreg, hTreg, hdreg, hQreg⟩
  have hcountEval : (Expr.var "copy.count").evalB B υ =
      some N := by
    simpa only [hcount] using
      (evalB_var (B := B) (σ := υ) (x := "copy.count")
        (by simpa only [hcount] using hNB))
  let θ := υ.setVar "vec.n" N
  have hsizeRun : Run B
      (.assign "vec.n" (.var "copy.count"))
      υ θ 2 := by
    simpa [θ, Expr.size] using Run.assign hcountEval
  have htagsLenθ : (θ.arrs "copy.tags").length = N := by
    simpa [θ, harrSetup] using htagsLen
  have hrowsLenθ : (θ.arrs "copy.rows").length = N := by
    simpa [θ, harrSetup] using hrowsLen
  obtain ⟨κ, hzeroTags, htagsZero, hvecNκ,
    harrOtherTags⟩ :=
    (Lax109476Proofs.RamZeroArray.fillConstant_spec
      B N 0 "copy.tags" hNB (by omega))
      θ ⟨htagsLenθ, by simp [θ]⟩
  have hrowsLenκ : (κ.arrs "copy.rows").length = N := by
    rw [harrOtherTags "copy.rows" (by decide)]
    exact hrowsLenθ
  obtain ⟨ready, hzeroRows, hrowsZero, _,
    harrOtherRows⟩ :=
    (Lax109476Proofs.RamZeroArray.fillConstant_spec
      B N 0 "copy.rows" hNB (by omega))
      κ ⟨hrowsLenκ, hvecNκ⟩
  have htagsZeroReady : ready.arrs "copy.tags" =
      List.replicate N 0 :=
    (harrOtherRows "copy.tags" (by decide)).trans
      htagsZero
  have hsourceReady : ready.arrs "source.tags" =
      rationalSourceTagArray u := by
    rw [harrOtherRows "source.tags" (by decide),
      harrOtherTags "source.tags" (by decide)]
    simpa [θ, harrSetup] using hsource
  have hstatic (x : String)
      (hxTags : x ∉ (Lax109476Proofs.RamZeroArray.fillConstant
        "copy.tags" 0).wvars)
      (hxRows : x ∉ (Lax109476Proofs.RamZeroArray.fillConstant
        "copy.rows" 0).wvars)
      (hxSize : x ≠ "vec.n") :
      ready.vars x = υ.vars x := by
    rw [hzeroRows.frame_var x hxRows,
      hzeroTags.frame_var x hxTags,
      hsizeRun.frame_var x (by simpa [Com.wvars] using hxSize)]
  have hnReady : ready.vars "copy.n" = n :=
    (hstatic "copy.n" (by decide) (by decide)
      (by decide)).trans hnυ
  have hkReady : ready.vars "copy.k" = k :=
    (hstatic "copy.k" (by decide) (by decide)
      (by decide)).trans hkυ
  have hTReady : ready.vars "copy.T" = T :=
    (hstatic "copy.T" (by decide) (by decide)
      (by decide)).trans hTυ
  have hQReady : ready.vars "copy.Q" = Q :=
    (hstatic "copy.Q" (by decide) (by decide)
      (by decide)).trans hQυ
  have hRowsReady : ready.vars "table.rows" = A :=
    (hstatic "table.rows" (by decide) (by decide)
      (by decide)).trans htableRows
  have hColsReady : ready.vars "table.cols" = M :=
    (hstatic "table.cols" (by decide) (by decide)
      (by decide)).trans htableCols
  have hOriginalsReady : ready.vars "copy.originals" =
      n * k :=
    (hstatic "copy.originals" (by decide) (by decide)
      (by decide)).trans horiginals
  have hTwiceReady : ready.vars "copy.twice" =
      2 * (n * k) :=
    (hstatic "copy.twice" (by decide) (by decide)
      (by decide)).trans htwice
  have hGoodLimitReady : ready.vars "copy.goodLimit" =
      n * k + universalGoodCount n k d :=
    (hstatic "copy.goodLimit" (by decide) (by decide)
      (by decide)).trans hgoodLimit
  have hLenReady : ready.vars "copy.interpLen" =
      2 * T - 1 :=
    (hstatic "copy.interpLen" (by decide) (by decide)
      (by decide)).trans hinterpLen
  have hCountReady : ready.vars "copy.count" = N :=
    (hstatic "copy.count" (by decide) (by decide)
      (by decide)).trans hcount
  obtain ⟨τ, hbuild, htagsτ, hrowsτ,
    hTτ, hcountτ, htableRowsτ,
    htableColsτ, houtτ⟩ :=
    (ExpandedPhysicalArrayProducerRAM.buildPhysicalArrays_spec
      hT hk hQ u B hAB hMB hNB hQB hnB hkB
      hTB hcountB horiginalsB htwiceB
      hgoodLimitB hinterpLenB hfourTB)
      ready ⟨hsourceReady, htagsZeroReady, hrowsZero,
        hnReady, hkReady, hTReady, hQReady, hRowsReady,
        hColsReady, hOriginalsReady, hTwiceReady,
        hGoodLimitReady, hLenReady, hCountReady⟩
  refine ⟨τ, ?_, htagsτ, hrowsτ,
    hTτ, hcountτ, htableRowsτ,
    htableColsτ, ?_⟩
  · have hr := hsetup.seq (hsizeRun.seq (hzeroTags.seq (hzeroRows.seq hbuild)))
    change Run B _ σ τ (172*N + 62)
    convert hr using 1 <;> first | rfl | (dsimp [N, M, A]; ring)
  · calc
      τ.out = ready.out := houtτ
      _ = κ.out := hzeroRows.out_eq (by decide)
      _ = θ.out := hzeroTags.out_eq (by decide)
      _ = υ.out := hsizeRun.out_eq (by decide)
      _ = σ.out := houtSetup

end ExpandedPhysicalArrayWorkspaceRAM
end FairDivision.FE.Hardness
