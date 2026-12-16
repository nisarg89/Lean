import SantaClaus.Hardness.SparseTraversal
import SantaClaus.Hardness.SparseSolver

/-! Transfer the SAT bound from the full instance size to the number of variables. -/
noncomputable section
namespace SantaClaus

-- uses: Sparse.traversal Sparse.solver
theorem sparsificationTransfer (ρ : ℝ) (hρ : 0 < ρ) (h : ρ < 1) :
    SATExp (fun n => (n : ℝ)^ρ) → VariableSaving := by
  exact Sparse.solver Sparse.traversal ρ hρ h

end SantaClaus
