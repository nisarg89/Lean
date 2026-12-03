import EF1FPO.StronglyPolynomial.CeilingAlgorithm
import EF1FPO.StronglyPolynomial.GridExecution
import EF1FPO.StronglyPolynomial.StrictSolver

/-! Assemble the native ceiling pass from the strict endpoint and powered-grid
programs. The pass, its reserved arena, and its uniform instruction and scalar
bounds are fixed before the public input. -/

set_option autoImplicit false

namespace EF1FPO.V5NativePass

open OAI.Optimization.LinearProgramming RAM RAM.Callable

theorem exists_pass :
    ∃ (arenaC arenaE : ℕ) (pass : Fragment) (_ : pass.FixedAccess)
      (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
      (C E : ℕ) (Q : Polynomial ℕ),
      V5CeilingStep.EndpointSound endpoints ∧ V5CeilingStep.GridSound grid ∧
        V5NativeProducer.PassSupplierReserved arenaC arenaE pass endpoints grid C E Q := by
  exact EF1FPO.StronglyPolynomial.CeilingAlgorithm.exists_pass
    EF1FPO.StronglyPolynomial.StrictCall.exists_run
    EF1FPO.StronglyPolynomial.PoweredGridService.uniform

end EF1FPO.V5NativePass
