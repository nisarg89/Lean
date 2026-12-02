import BalancedFairDivision.Addendum.SmallThreeGridChoices
import BalancedFairDivision.Addendum.SmallThreePlanarHats
import BalancedFairDivision.Addendum.SmallThreeSparseDistance

/-! A supported global grid hat is the corresponding planar hat. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreePlanarGrid

open FairDivision.Topology
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel SmallThreeGridRows SmallThreeGridChoices
open SmallThreeHatGeometry SmallThreePlanarHats SmallThreeSparseDistance
open scoped BigOperators

theorem hat_eq_planar {m : ℕ} {x : slice 3} (R : RowCoordinates x) {u v : Fin 3}
    (different : u ≠ v) (others : ∀ s, s ≠ u → s ≠ v → R.first s = R.last s)
    (k : GridVertex m) (supported : gridSupport k.val ⊆ finiteSimplexSupport x.val) :
    hat x k = planarHat (sourceChoice m R u) (sourceChoice m R v)
      ((gridChoice R k u).val : ℝ) ((gridChoice R k v).val : ℝ) := by
  let f := scaled m x
  let g (a : Vertex 3) := ((k.val a).val : ℝ)
  have totals (s : Fin 3) : (∑ c : Slot 3, f (s, c)) = ∑ c : Slot 3, g (s, c) := by
    rw [show (∑ c : Slot 3, f (s, c)) = m from scaled_row_total m x s]
    unfold g
    exact_mod_cast (k.property.1 s).symm
  have outside (s : Fin 3) (c : Slot 3) (first : c ≠ R.first s) (last : c ≠ R.last s) :
      f (s, c) = g (s, c) := by
    rw [show f (s, c) = 0 from scaled_zero_outside R first last]
    unfold g
    rw [gridValue_zero_outside R supported first last, Nat.cast_zero]
  have choices (s : Fin 3) : f (s, R.first s) - g (s, R.first s) =
      sourceChoice m R s - ((gridChoice R k s).val : ℝ) := by
    by_cases same : R.first s = R.last s
    · have total : (∑ c : Slot 3, (f (s, c) - g (s, c))) = 0 := by
        rw [Finset.sum_sub_distrib, totals, sub_self]
      have atFirst : f (s, R.first s) - g (s, R.first s) = 0 := by
        calc
          _ = ∑ c : Slot 3, (f (s, c) - g (s, c)) := by
            symm
            apply Finset.sum_eq_single (R.first s)
            · intro c _ notFirst
              rw [outside s c notFirst (by rwa [← same]), sub_self]
            · simp
          _ = 0 := total
      rw [atFirst]
      simp [sourceChoice, gridChoice, same]
    · simp [sourceChoice, gridChoice, same, f, g]
  change max 0 (1 - gridDistance f g) = _
  unfold planarHat
  rw [gridDistance_supported R different others f g totals outside]
  dsimp only
  rw [choices u, choices v]


end FairDivision.BF.Addendum.SmallThreePlanarGrid
