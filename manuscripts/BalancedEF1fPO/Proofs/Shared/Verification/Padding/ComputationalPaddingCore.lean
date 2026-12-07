import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingData
import BalancedEF1fPO.Proofs.Shared.Verification.Padding.PaddingExistence

/-!
# Mathematical core of the computational padding reduction

The paper's polynomial-time padding proposition uses the already certified
zero-valued dummy construction. This file records its explicit instance size
and the correctness of projecting a balanced fair and fractionally efficient
solver output. A bit-level encoding and running-time theorem is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The padded instance keeps every original item value unchanged. -/
@[simp] theorem paddedValue_original {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n) (g : Fin m) :
    paddedValue v i (Fin.castAdd (dummyCount n m) g) = v i g := by
  simp [paddedValue]

/-- Every added dummy item has value zero for every agent. -/
@[simp] theorem paddedValue_dummy {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n)
    (g : Fin (dummyCount n m)) :
    paddedValue v i (Fin.natAdd m g) = 0 := by
  simp [paddedValue]

/-- The explicit output projection preserves EF[1,1] and turns constrained
fractional Pareto optimality into unconstrained fractional Pareto optimality.
The balance premise states the solver's promised output format. -/
theorem paddedSolverOutput_projects {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ)
    (B : Allocation n (m + dummyCount n m))
    (_hbal : IsBalanced B)
    (hfair : IsEF11 (additiveAsBundleValue (paddedValue v)) B)
    (hfpo : IsConstrainedFPO (paddedValue v) B) :
    IsEF11 (additiveAsBundleValue v) (projectPaddedAllocation B) ∧
      IsUnconstrainedFPO v (projectPaddedAllocation B) := by
  refine ⟨ef11_projectPaddedAllocation v B hfair, ?_⟩
  by_cases hone : n = 1
  · subst n
    obtain ⟨A, _, hA⟩ :=
      exists_ef11_unconstrainedFPO 1 m (by omega) v
    have hEq : A = projectPaddedAllocation B := by
      funext g
      exact Subsingleton.elim _ _
    simpa only [hEq] using hA
  by_cases hm : m = 0
  · subst m
    obtain ⟨A, _, hA⟩ :=
      exists_ef11_unconstrainedFPO n 0 hn v
    have hEq : A = projectPaddedAllocation B := by
      funext g
      exact Fin.elim0 g
    simpa only [hEq] using hA
  exact constrainedFPO_projectPaddedAllocation
    (by omega) (Nat.pos_of_ne_zero hm) v B hfpo

end FairDivision.FE
