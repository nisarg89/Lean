import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceRationalTagRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagListBridge
import Mathlib.Tactic

/-!
# One decoded rational source cell to a finite category

The existing public rational-entry reader fills canonical sign,
numerator, and denominator arrays. This fixed cell command loads one
such triple and classifies it as zero, middle, or one.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceTagCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open ExpandedSourceRationalTagRAM

/-- Load and classify the current flat source valuation. -/
def classifyCurrent : Com :=
  .seq (loadLeft "fe.v") classifyLoaded

/-- One represented, promised source rational receives exactly its
public finite category. -/
theorem classifyCurrent_spec
    (B : ℕ) (qs : List ℚ) (i : ℕ)
    (hi : i < qs.length) (hiB : i < B)
    (hthreeB : 2 < B)
    (hnumB : qs[i].num.natAbs < B)
    (hdenB : qs[i].den < B)
    (hpromise : qs[i] = 0 ∨ qs[i] = 1 / 2 ∨
      qs[i] = 1) :
    Spec B
      (fun σ =>
        Represents "fe.v" qs σ ∧
        σ.vars "vec.i" = i)
      classifyCurrent
      (fun σ τ =>
        τ.vars "copy.tag" =
          expandedEntryCategory qs[i] ∧
        τ.arrs = σ.arrs ∧
        τ.vars "vec.i" = i ∧
        τ.out = σ.out)
      27 := by
  intro σ ⟨hrep, hidx⟩
  obtain ⟨υ, hload, hleft, hidxυ, harrυ⟩ :=
    (loadLeft_frame_spec B "fe.v" qs i hi
      (by omega) hiB hnumB hdenB)
      σ ⟨hrep, hidx⟩
  obtain ⟨τ, hclass, htag, harrτ, houtτ⟩ :=
    (classifyLoaded_spec B
      (rationalSign qs[i]) qs[i].num.natAbs
      qs[i].den
      (by have h := rationalSign_le_one qs[i]; omega)
      hnumB hdenB hthreeB)
      υ hleft
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [classifyCurrent] using hload.seq hclass
  · exact htag.trans
      (representedSourceCategory_correct qs[i] hpromise)
  · exact harrτ.trans harrυ
  · rw [hclass.frame_var "vec.i" (by decide)]
    exact hidxυ
  · exact houtτ.trans (hload.out_eq (by decide))

end ExpandedSourceTagCellRAM
end FairDivision.FE.Hardness
