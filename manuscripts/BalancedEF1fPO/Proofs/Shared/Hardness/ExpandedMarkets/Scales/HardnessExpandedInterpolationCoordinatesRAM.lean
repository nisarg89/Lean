import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericPhysicalCategory
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInteriorCoordinatesRAMCore
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed RAM interpolation-row coordinate decoder

After the two `nk` copy populations, an intermediate row is encoded as
`(2T-1)*sourceAgent+t`. The command below uses bounded subtraction,
division, multiplication, and remainder subtraction to recover both
indices. It also decodes an original good's source coordinate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedInterpolationCoordinatesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The decoded interpolation coordinates equal the named source
agent, row index, and source good on promised expanded indices. -/
theorem decodeCoordinates_interpolation_spec
    {n k T : ℕ} (hT : 0 < T) (hk : 0 < k)
    (i h : Fin n) (t : Fin (2 * T - 1))
    (c : Fin k) (B : ℕ)
    (hrowB :
      2 * n * k + (2 * T - 1) * i.val + t.val < B)
    (hgoodB : k * h.val + c.val < B)
    (htwiceB : 2 * (n * k) < B)
    (hlenB : 2 * T - 1 < B) (hkB : k < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.row" =
          2 * n * k + (2 * T - 1) * i.val + t.val ∧
        σ.vars "copy.good" = k * h.val + c.val ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.interpLen" = 2 * T - 1 ∧
        σ.vars "copy.k" = k)
      decodeCoordinates
      (fun σ τ =>
        τ.vars "copy.srcRow" = i.val ∧
        τ.vars "copy.t" = t.val ∧
        τ.vars "copy.srcGood" = h.val ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      18 := by
  intro σ hσ
  obtain ⟨τ, hr, hoff, hrow, ht, hgood, harr, hout⟩ :=
    decodeCoordinates_spec B
      (2 * n * k + (2 * T - 1) * i.val + t.val)
      (k * h.val + c.val) (2 * (n * k))
      (2 * T - 1) k
      hrowB hgoodB htwiceB hlenB hkB σ hσ
  have hcoords := interpolationBlock_div_mod
    (n := n) (k := k) hT i t
  have hgoodDiv := (originalBlock_div_copy
    hk i h ⟨0, by omega⟩ c).2
  refine ⟨τ, hr, ?_, ?_, ?_, harr, hout⟩
  · simpa [hcoords.1] using hrow
  · have hval := congrArg Fin.val hcoords.2
    simpa [numericInterpolationIndex] using ht.trans hval
  · simpa [hgoodDiv] using hgood

end ExpandedInterpolationCoordinatesRAM
end FairDivision.FE.Hardness
