import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagLookup
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceNaturalMatrixReadRAM
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# One physical source-tag array read

The expanded copied-market producer reads a three-value source tag at
row-major offset `n*i+h`. This fixed instruction establishes the exact
value and an explicit RAM cost for one promised source cell.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceTagReadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem readSourceTag_spec
    {n : ℕ} (B : ℕ)
    (sourceTag : Fin n → Fin n → ℕ)
    (i h : Fin n)
    (hnB : n < B) (hcountB : n * n < B)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.arrs "source.tags" = sourceTagArrayWords sourceTag ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.srcRow" = i.val ∧
        σ.vars "copy.srcGood" = h.val)
      readSourceTag
      (fun σ τ =>
        τ.vars "copy.srcTag" = sourceTag i h ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      7 := by
  exact readSourceTag_of_bounded_spec B sourceTag i h hnB hcountB
    (by have h := htag i h; omega)

end ExpandedSourceTagReadRAM
end FairDivision.FE.Hardness
