import ArithmeticPrograms.RAM.RamArrayExtentInvariant
import Lax808846Proofs.Frame

/-!
# Physical array capacities are preserved by every RAM command

The RAM language has reads and writes to fixed arrays and no resizing
operation.  This invariant lets a long physical producer retain its
initial capacity facts even when many of its banks have been filled.
It is independent of the contents and of the command's write set.
-/

set_option autoImplicit false

namespace FairDivision.FE.RAMArrayLengthPreservation

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Every terminating RAM execution preserves every array length. -/
theorem bigStep_array_length
    {command : Com} {σ τ : Env} {cost : ℕ}
    (h : BigStep command σ τ cost) (a : String) :
    (τ.arrs a).length = (σ.arrs a).length := by
  exact FairDivision.Optimization.bigStep_array_length h a

/-- Bounded and costed execution inherits the same capacity invariant. -/
theorem run_array_length
    {B cost : ℕ} {command : Com} {σ τ : Env}
    (h : Run B command σ τ cost) (a : String) :
    (τ.arrs a).length = (σ.arrs a).length := by
  exact FairDivision.Optimization.run_array_length h a

/-- Initialization is the only source of array capacities. -/
theorem run_initial_array_length
    {B cost : ℕ} {command : Com} {τ : Env}
    (capacity : String → ℕ) (input : List ℕ)
    (h : Run B command (initEnv capacity input) τ cost)
    (a : String) :
    (τ.arrs a).length = capacity a := by
  rw [run_array_length h a]
  simp [initEnv]

end FairDivision.FE.RAMArrayLengthPreservation
