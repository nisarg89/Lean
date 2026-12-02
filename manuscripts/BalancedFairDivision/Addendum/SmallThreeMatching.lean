import BalancedFairDivision.Addendum.CakeFavoriteMatching
import BalancedFairDivision.Addendum.SmallAgentHallMap

/-! Favorite matching applied to the Hall scores of an equivariant allocation map. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeMatching

open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteMatching
open SmallAgentFlag SmallAgentHallMap
open scoped BigOperators

theorem three_agents_from_equivariant_flag_map {m : ℕ}
    (v : Fin 3 → Finset (Fin m) → ℝ) (f : C(↥(slice 3), FlagPoint 3 m))
    (equivariant : ∀ (p : Equiv.Perm (Fin 3)) (x : slice 3),
      (f ⟨relabel p x.val, relabel_mem_slice p x.property⟩).val = relabelWeights p (f x).val) :
    ∃ A : Allocation 3 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧ IsEF11 v A := by
  let score : C(↥(slice 3), Fin 3 → ℝ) :=
    ⟨fun x => hallScore v (f x), (hallScore_continuous v).comp f.continuous⟩
  have scoreEquivariance (p : Equiv.Perm (Fin 3)) (x : slice 3) (s : Fin 3) :
      score ⟨relabel p x.val, relabel_mem_slice p x.property⟩ (p s) = score x s := by
    have transport := congrFun (hallScore_relabel v p (f x)
      (f ⟨relabel p x.val, relabel_mem_slice p x.property⟩) (equivariant p x)) (p s)
    change hallScore v (f ⟨relabel p x.val, relabel_mem_slice p x.property⟩) (p s) =
      hallScore v (f x) s
    simpa only [Equiv.symm_apply_apply] using transport
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨point, assignment, favorite⟩ := exists_favorite_matching_primePower (p := 3) (r := 1)
    (by decide) (fun _ => score) (fun _ => scoreEquivariance)
  have constant (s : Fin 3) : hallScore v (f point) s = hallScore v (f point) 0 := by
    obtain ⟨i, hi⟩ := assignment.surjective s
    obtain ⟨j, hj⟩ := assignment.surjective 0
    have opposite := favorite j s
    have forward := favorite i 0
    rw [hj] at opposite
    rw [hi] at forward
    exact le_antisymm opposite forward
  have sum : (3 : ℝ) * hallScore v (f point) 0 = 0 := by
    have hsum : (∑ _ : Fin 3, hallScore v (f point) 0) = 0 := by
      calc
        _ = ∑ s : Fin 3, hallScore v (f point) s :=
          Finset.sum_congr rfl (fun s _ => (constant s).symm)
        _ = 0 := hallScore_sum_zero (by decide) v (f point)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using hsum
  have zero : hallScore v (f point) 0 = 0 := (mul_eq_zero.mp sum).resolve_left (by norm_num)
  apply exists_fair_of_hallScore_zero (by decide) v (f point)
  funext s
  exact (constant s).trans zero


end FairDivision.BF.Addendum.SmallThreeMatching
