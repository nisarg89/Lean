import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSegmentCopyLoopRAM
import Mathlib.Tactic

/-!
# Concatenated market blocks are valid segment-copy targets

The listed buyer and good arrays are concatenations of the manuscript's
local blocks. These elementary slice facts connect such a concatenation
to the costed global-array copy program. In particular, a scratch array
may have a uniform unused suffix; the copy reads only the current local
block.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketSegmentLayout

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketSegmentCopyStepRAM
open MarketSegmentCopyLoopRAM

theorem targetSegment_append
    («prefix» block suffix : List ℕ) :
    TargetSegment
      («prefix» ++ block ++ suffix) block
      «prefix».length := by
  refine ⟨by simp, ?_⟩
  intro j hj hglobal
  rw [List.getElem_append_left (by simpa using hj)]
  rw [List.getElem_append_right (by omega)]
  simp


theorem sourcePrefix_append
    (src : String) (block extra : List ℕ)
    (σ : Env)
    (hsrc : σ.arrs src = block ++ extra) :
    SourcePrefix src block σ := by
  intro j hj
  rw [hsrc]
  rw [List.getElem?_append_left hj,List.getElem?_eq_getElem hj]


/-- Copy one prewritten local descriptor block into its exact location
in the global descriptor field, retaining the preceding market prefix. -/
theorem copyAppendedBlock_spec
    (src dst : String) (hneq : src ≠ dst)
    («prefix» block suffix extra : List ℕ)
    (B : ℕ)
    (hNB : («prefix» ++ block ++ suffix).length < B)
    (hword : ∀ w ∈ block, w < B) :
    Spec B
      (fun σ =>
        PrefixFilled («prefix» ++ block ++ suffix)
          (σ.arrs dst) «prefix».length ∧
        σ.arrs src = block ++ extra ∧
        σ.vars "segment.base" = «prefix».length ∧
        σ.vars "segment.count" = block.length)
      (copySegment src dst)
      (fun σ τ =>
        PrefixFilled («prefix» ++ block ++ suffix)
          (τ.arrs dst) («prefix».length + block.length) ∧
        SourcePrefix src block τ ∧
        τ.vars "segment.i" = block.length ∧
        τ.vars "segment.base" = «prefix».length ∧
        τ.vars "segment.count" = block.length ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (14 * block.length + 6) := by
  have hsegment := targetSegment_append «prefix» block suffix
  have hcopy := copySegment_spec src dst hneq
    («prefix» ++ block ++ suffix) block «prefix».length B
    hsegment hNB hword
  intro σ ⟨hp, hsrc, hbase, hcount⟩
  exact hcopy σ
    ⟨hp, sourcePrefix_append src block extra σ hsrc,
      hbase, hcount⟩

end MarketSegmentLayout
end FairDivision.FE.Hardness
