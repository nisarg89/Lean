import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPFlatCode
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPHeight
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Bank and descriptor bounds for the common-gain LP

The common-LP selector reads only copied valuation entries and incumbent
buyer utilities from its rational source bank.  Every such coordinate
is in range and meets the query's uniform rational height.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open FairDivision.FE
open Lax109476Proofs.RationalArithmeticBounds

/-- Every matrix code is a literal or a negative copied valuation. -/
theorem matrixCode_bounds {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) (v : CommonLPVar A) :
    (matrixCode r v).kind ≤ 3 ∧
    ((matrixCode r v).kind = 3 →
      (matrixCode r v).negative ≤ 1 ∧
      (matrixCode r v).bankIndex <
        (sourceBank w x).length) := by
  have hlen := sourceBank_length w x
  cases r with
  | inl row =>
      cases row with
      | inl i =>
          cases v with
          | inl jg =>
              rcases jg with ⟨j, g⟩
              by_cases hij : i = j <;> simp [matrixCode, hij]
          | inr flag => simp [matrixCode]
      | inr g =>
          cases v with
          | inl jh =>
              rcases jh with ⟨j, h⟩
              by_cases hgh : g = h <;> simp [matrixCode, hgh]
          | inr flag => simp [matrixCode]
  | inr i =>
      cases v with
      | inl jg =>
          rcases jg with ⟨j, g⟩
          have hindex : i.val * A + g.val < A * A := by
            have h := (finProdFinEquiv (i, g)).isLt
            simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h
          have hbank : i.val * A + g.val < (sourceBank w x).length := by
            rw [hlen]
            omega
          by_cases hij : i = j
          · subst j
            simp [matrixCode, hbank]
          · simp [matrixCode, hij]
      | inr flag =>
          cases flag <;> simp [matrixCode]

/-- Every right-side code is literal or the incumbent utility of an
in-range buyer. -/
theorem boundCode_bounds {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) :
    (boundCode r).kind ≤ 3 ∧
    ((boundCode r).kind = 3 →
      (boundCode r).negative ≤ 1 ∧
      (boundCode r).bankIndex <
        (sourceBank w x).length) := by
  cases r with
  | inl row =>
      simp [boundCode]
  | inr i =>
      simp [boundCode, sourceBank_length]

/-- The entire flat common-LP stream uses valid four-way codes. -/
theorem flatCode_bounds {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (t : Fin (entryCount A)) :
    (flatCode A t).kind ≤ 3 ∧
    ((flatCode A t).kind = 3 →
      (flatCode A t).negative ≤ 1 ∧
      (flatCode A t).bankIndex <
        (sourceBank w x).length) := by
  have hobjective (v : CommonLPVar A) :
      (objectiveCode v).kind ≤ 3 ∧
      ((objectiveCode v).kind = 3 →
        (objectiveCode v).negative ≤ 1 ∧
        (objectiveCode v).bankIndex < (sourceBank w x).length) := by
    cases v with
    | inl ig => simp [objectiveCode]
    | inr flag => cases flag <;> simp [objectiveCode]
  unfold flatCode
  dsimp only
  split_ifs
  · exact matrixCode_bounds w x _ _
  · exact boundCode_bounds w x _
  · exact hobjective _

/-- Every copied valuation and incumbent utility fits the exact
common-LP rational height. -/
theorem sourceBank_height {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H) :
    ∀ q ∈ sourceBank w x,
      Height q (queryHeight A H) := by
  intro q hq
  simp only [sourceBank, List.mem_append] at hq
  rcases hq with hwcell | hucell
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hwcell
    let ig := finProdFinEquiv.symm t
    exact height_mono (w ig.1 ig.2)
      (hw ig.1 ig.2)
      (by dsimp [queryHeight]; omega)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hucell
    exact height_mono (ownUtility w x i)
      (ownUtility_height w x hw hx i)
      (by dsimp [queryHeight]; omega)

end RationalCommonLP
end FairDivision.FE.Hardness
