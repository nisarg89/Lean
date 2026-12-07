import FairDivision.Statements.Existence
import FairDivision.Computation.Optimization.Convexity.ApproxFairEfficient
import FairDivision.Computation.Optimization.Convexity.FiniteTolerance
import FairDivision.Computation.Optimization.Flow.ResidualEF11
import FairDivision.Computation.Optimization.Flow.ResidualSwapEF
import FairDivision.Computation.Optimization.Convexity.FewItems
import FairDivision.Basic

/-!
# Certified existence for balanced signed additive fair division

This is the reviewed final theorem statement for Section 3 of the
mixed-manna manuscript. The proof obtains a constrained fPO allocation
with arbitrarily small fairness residual, uses finiteness to make the
residual nonpositive, and extracts EF[1,1] and exact-balance swap EF.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Balanced EF[1,1] and constrained fPO for arbitrary signed additive
valuations, with swap EF under exact balance. -/
theorem exists_balanced_ef11_fpo :
    FairDivision.Statements.balancedFairEfficient := by
  intro n m hn v
  by_cases hone : n = 1
  · subst n
    exact FairDivision.balancedFairEfficient_one m v
  by_cases hmn : n ≤ m
  · obtain ⟨A, hfpo, hres⟩ :=
      Optimization.exists_exact_residual_of_arbitrary_tolerance
        hn hmn v (fun A => IsConstrainedFPO v A.1)
        (fun gamma hgamma =>
          Optimization.exists_approx_fair_constrainedFPO
            hn hmn v gamma hgamma)
    refine ⟨A.1, A.2, ?_, hfpo, ?_⟩
    · exact Optimization.ef11_of_fairnessResidual_nonpos
        hn hmn v A hres
    · intro hdiv
      exact Optimization.swapEF_of_fairnessResidual_nonpos
        hn hmn hdiv v A hres
  · exact FairDivision.balancedFairEfficient_of_items_lt_agents
      hn (Nat.lt_of_not_ge hmn) v

end FairDivision.FE
