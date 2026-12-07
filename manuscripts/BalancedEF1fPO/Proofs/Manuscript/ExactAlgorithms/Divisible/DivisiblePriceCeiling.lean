import FairDivision.Markets.FiniteAllocations.DivisibleBudgetRow
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePriceBestResponse

/-!
# The price-ceiling exclusion in the finite divisible pseudo-market

With one unit of each item, each of `n` agents has budget one. If an item
price exceeds `n`, aggregate demand for that item is strictly below one.
This excludes a ceiling-priced coordinate at a joint price-allocation
Kakutani fixed point, so all item-supply excesses are nonpositive.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- An item priced above the sum of all agent budgets cannot be fully demanded. -/
theorem divisible_demand_below_one_at_high_price {n m : ℕ}
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (g : Fin m) (cap : ℝ)
    (hcap : (n : ℝ) < cap)
    (hp : ∀ h, 0 ≤ p h)
    (hx : ∀ i h, 0 ≤ x i h)
    (hbudget : ∀ i, divisibleBundleCost p (x i) ≤ 1)
    (hpg : p g = cap) :
    (∑ i : Fin n, x i g) < 1 := by
  have hsingle (i : Fin n) :
      p g * x i g ≤ divisibleBundleCost p (x i) := by
    unfold divisibleBundleCost
    exact Finset.single_le_sum
      (fun h _ => mul_nonneg (hp h) (hx i h)) (Finset.mem_univ g)
  have htotal : cap * (∑ i : Fin n, x i g) ≤ (n : ℝ) := by
    calc
      cap * (∑ i : Fin n, x i g) =
          ∑ i : Fin n, p g * x i g := by rw [hpg, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => (hsingle i).trans (hbudget i))
      _ = (n : ℝ) := by simp
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i g :=
    Finset.sum_nonneg (fun i _ => hx i g)
  by_contra hnot
  have hge : 1 ≤ ∑ i : Fin n, x i g := le_of_not_gt hnot
  have hcap0 : 0 ≤ cap := le_of_lt ((Nat.cast_nonneg n).trans_lt hcap)
  have hmul := mul_nonneg hcap0 (sub_nonneg.mpr hge)
  nlinarith

/-- The price best response cannot reach a ceiling above total budget. -/
theorem divisible_no_ceiling_price_at_best_response {n m : ℕ}
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (g : Fin m) (cap : ℝ)
    (hcap : (n : ℝ) < cap)
    (hp : ∀ h, 0 ≤ p h)
    (hx : ∀ i h, 0 ≤ x i h)
    (hbudget : ∀ i, divisibleBundleCost p (x i) ≤ 1)
    (hbest : p ∈ divisiblePriceBestResponse m cap
      (fun h => (∑ i : Fin n, x i h) - 1)) :
    p g < cap := by
  by_contra hnot
  have hge : cap ≤ p g := le_of_not_gt hnot
  have hle : p g ≤ cap := (hbest.1 g (Set.mem_univ g)).2
  have hpg : p g = cap := le_antisymm hle hge
  have hshort := divisible_demand_below_one_at_high_price
    p x g cap hcap hp hx hbudget hpg
  have hneg : (∑ i : Fin n, x i g) - 1 < 0 := by linarith
  have hzero := divisiblePriceBestResponse_neg
    (le_of_lt ((Nat.cast_nonneg n).trans_lt hcap)) hbest g hneg
  have hcap_pos : 0 < cap := (Nat.cast_nonneg n).trans_lt hcap
  linarith

/-- The joint Kakutani fixed point satisfies item-supply inequalities. -/
theorem divisible_supply_le_one_at_best_response {n m : ℕ}
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (g : Fin m) (cap : ℝ)
    (hcap : (n : ℝ) < cap)
    (hp : ∀ h, 0 ≤ p h)
    (hx : ∀ i h, 0 ≤ x i h)
    (hbudget : ∀ i, divisibleBundleCost p (x i) ≤ 1)
    (hbest : p ∈ divisiblePriceBestResponse m cap
      (fun h => (∑ i : Fin n, x i h) - 1)) :
    (∑ i : Fin n, x i g) ≤ 1 := by
  have hbelow := divisible_no_ceiling_price_at_best_response
    p x g cap hcap hp hx hbudget hbest
  by_contra hnot
  have hpos : 0 < (∑ i : Fin n, x i g) - 1 := by linarith
  have hceiling := divisiblePriceBestResponse_pos
    ((Nat.cast_nonneg n).trans_lt hcap) hbest g hpos
  linarith

/-- A positively priced item clears exactly at the joint fixed point. -/
theorem divisible_supply_eq_one_of_positive_price {n m : ℕ}
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (g : Fin m) (cap : ℝ)
    (hcap : (n : ℝ) < cap)
    (hp : ∀ h, 0 ≤ p h)
    (hx : ∀ i h, 0 ≤ x i h)
    (hbudget : ∀ i, divisibleBundleCost p (x i) ≤ 1)
    (hpos : 0 < p g)
    (hbest : p ∈ divisiblePriceBestResponse m cap
      (fun h => (∑ i : Fin n, x i h) - 1)) :
    (∑ i : Fin n, x i g) = 1 := by
  have hle := divisible_supply_le_one_at_best_response
    p x g cap hcap hp hx hbudget hbest
  by_contra hne
  have hneg : (∑ i : Fin n, x i g) - 1 < 0 := by
    have hlt : (∑ i : Fin n, x i g) < 1 := lt_of_le_of_ne hle hne
    linarith
  have hzero := divisiblePriceBestResponse_neg
    (le_of_lt ((Nat.cast_nonneg n).trans_lt hcap)) hbest g hneg
  linarith

end FairDivision.FE
