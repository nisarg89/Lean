import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGroupCountUniformBound
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput

/-!
# Costed FE market role-group population assignment

The block writer asks for one group population at a time.  All eleven
choices are the manuscript's fixed formulas on the two degree words,
with bounded evaluation supplied by the uniform local-count bound.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketGroupCountAssignRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr MarketGroupCountExpr

variable (s : ThresholdMarketScale) (g : Group)

/-- Store the exact size of the selected buyer or good group. -/
def assignGroupSize : Com :=
  .assign "descriptor.size" (g.expr s)

theorem assignGroupSize_run
    (B h o : ℕ) (σ : Env)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    ∃ τ, Run B (assignGroupSize s g) σ τ
      (1 + (g.expr s).size) ∧
      τ.vars "descriptor.size" = g.count s h o ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let τ := σ.setVar "descriptor.size"
    (g.count s h o)
  have heval := Group.expr_evalB_uniform
    s g σ h o B hh ho hh2 ho2 hB
  have hr : Run B (assignGroupSize s g)
      σ τ (1 + (g.expr s).size) := by
    simpa [assignGroupSize, τ] using
      (Run.assign heval)
  refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hh
  · simpa [τ, Env.setVar] using ho
  · rfl
  · rfl
  · rfl

end MarketGroupCountAssignRAM
end FairDivision.FE.Hardness
