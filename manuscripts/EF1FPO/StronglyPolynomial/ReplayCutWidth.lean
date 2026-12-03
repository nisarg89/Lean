import EF1FPO.StronglyPolynomial.NativeShortQuery
import EF1FPO.StronglyPolynomial.EllipsoidStepRAM

/-! Size of the exact signed normal passed from replay to the ellipsoid step. -/

set_option autoImplicit false

namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM
open V5NativeShortQuery (Normal)
open V5RamSize
open scoped BigOperators

theorem first_cut_width {n D : ℕ} (r q : Fin D → ℚ) (p : V5Exact.Paths n D)
    (positive : ∀ i, 0 < r i) (length : ∀ i, (p i).length ≤ n) (k : ℕ)
    (a : Normal D) (ha : V5NativeShortQuery.first r q p = some a) :
    ∀ i, ratBits ((-(a i) : ℤ) : ℚ) ≤ V5EllipsoidStepRAM.width D (2*n+2) k := by
  let M := 2*n+2
  have bounded : V5SignSearch.Bounded M a :=
    (V5ExactSearch.firstCut_sound r q positive _ (V5Exact.record_bounded p length) a ha).1
  have sb : M ≤ V5EllipsoidSqrtBounds.scalarBudget D M := by
    unfold V5EllipsoidSqrtBounds.scalarBudget
    exact le_trans (by omega) (le_max_left _ _)
  have mh : M ≤ V5EllipsoidStepRAM.matrixHeight D M := by
    unfold V5EllipsoidStepRAM.matrixHeight
    omega
  have sw : 3+2*M ≤ V5EllipsoidStepRAM.width D M k := by
    unfold V5EllipsoidStepRAM.width V5EllipsoidMatrix.width V5EllipsoidMatrix.rawHeight
    omega
  intro i
  have bc : (a i).natAbs ≤ M := (Finset.single_le_sum (f := fun j => (a j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans bounded
  have ht : Height M (((-(a i) : ℤ)) : ℚ) := by
    constructor
    · simpa using bc.trans ((show M ≤ 2^M from Nat.lt_two_pow_self.le))
    · simpa using Nat.one_le_pow M 2 (by decide)
  exact ht.ratBits.trans sw

end EF1FPO.V5ReplayPairRAM.TrialReplay
