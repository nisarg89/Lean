import ArithmeticPrograms.RAM.RamArrayExtentInvariant

/-!
# Array capacity is invariant under IMP+ execution

The market writer reuses one physical scratch allocation at every
source vertex. IMP+ has stores but no array allocation instruction, so
every run preserves every array's length, including arrays it writes.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketArrayLengthFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem BigStep.array_length
    {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStep c σ τ k) (a : String) :
    (τ.arrs a).length = (σ.arrs a).length := by
  exact FairDivision.Optimization.bigStep_array_length h a

theorem Run.array_length
    {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K) (a : String) :
    (τ.arrs a).length = (σ.arrs a).length :=
  FairDivision.Optimization.run_array_length h a

end MarketArrayLengthFrame
end FairDivision.FE.Hardness
