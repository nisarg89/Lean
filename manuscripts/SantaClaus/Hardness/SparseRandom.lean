import SantaClaus.Hardness.SparseRandomCore
import SantaClaus.Hardness.SparseTraversal

/-! One-sided SAT time savings in the number of variables. -/
namespace SantaClaus.Sparse

theorem randomTransfer (ρ : ℝ) (hρ : 0 < ρ) (h₁ : ρ < 1)
    (h : RandomSATTime (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ρ))) :
    ∃ (M : RandomMachine) (C d : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      ∀ (v : ℕ) (cs : List (List (Fin v × Bool))), (∀ c ∈ cs, c.length ≤ 3) →
        let s := SATInput.cnf v cs
        HaltsBy M (satBits s) ((2 : ℝ) ^ (C * (v : ℝ)^ρ) * ((satBits s).length + 1 : ℝ)^d) ∧
        OneSidedSC M (satBits s) (satYes s) := by
  exact randomSolver traversal ρ hρ h₁ h

end SantaClaus.Sparse
