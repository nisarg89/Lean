import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Reindexing a restricted HZ market

A finite matching market does not depend on the order in which buyer and good
roles are serialized. This file transports a restricted approximate HZ answer
through separate buyer and good permutations. It allows the costed market
serializer to use deterministic indices while the analytic gadget proof keeps
its original tagged-role indexing.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {A : ℕ}

/-- Pull a two-dimensional market table back through buyer and good indices. -/
def reindexMarketTable (rows cols : Fin A ≃ Fin A)
    (a : Fin A → Fin A → ℝ) : Fin A → Fin A → ℝ :=
  fun i g => a (rows i) (cols g)

/-- Pull a good-indexed price vector back through good indices. -/
def reindexMarketPrices (cols : Fin A ≃ Fin A)
    (p : Fin A → ℝ) : Fin A → ℝ :=
  fun g => p (cols g)

private theorem sum_reindex_goods (cols : Fin A ≃ Fin A)
    (f : Fin A → ℝ) :
    (∑ g : Fin A, f (cols g)) = ∑ g : Fin A, f g := by
  exact Equiv.sum_comp cols f

private theorem sum_reindex_buyers (rows : Fin A ≃ Fin A)
    (f : Fin A → ℝ) :
    (∑ i : Fin A, f (rows i)) = ∑ i : Fin A, f i := by
  exact Equiv.sum_comp rows f

/-- A matching matrix remains doubly stochastic after independent row and
column permutations. -/
theorem matching_reindex (rows cols : Fin A ≃ Fin A)
    (x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x) :
    IsMatchingFractional (reindexMarketTable rows cols x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i g
    exact hx.1 (rows i) (cols g)
  · intro i
    change (∑ g : Fin A, x (rows i) (cols g)) = 1
    rw [sum_reindex_goods cols]
    exact hx.2.1 (rows i)
  · intro g
    change (∑ i : Fin A, x (rows i) (cols g)) = 1
    rw [sum_reindex_buyers rows (fun i => x i (cols g))]
    exact hx.2.2 (cols g)

/-- Spending is invariant under simultaneous reindexing of the goods. -/
theorem matchingSpending_reindex (rows cols : Fin A ≃ Fin A)
    (x : Fin A → Fin A → ℝ) (p : Fin A → ℝ) (i : Fin A) :
    matchingSpending (reindexMarketPrices cols p)
        (reindexMarketTable rows cols x) i =
      matchingSpending p x (rows i) := by
  change (∑ g : Fin A, x (rows i) (cols g) * p (cols g)) =
    ∑ g : Fin A, x (rows i) g * p g
  exact sum_reindex_goods cols (fun g => x (rows i) g * p g)

/-- A feasible comparison bundle remains feasible when good indices are
permuted. The inverse direction is obtained by applying this to `cols.symm`. -/
theorem hzBudgetBundle_reindex (cols : Fin A ≃ Fin A)
    (p y : Fin A → ℝ) (hy : IsHZBudgetBundle p y) :
    IsHZBudgetBundle (reindexMarketPrices cols p)
      (fun g => y (cols g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact hy.1 (cols g)
  · change (∑ g : Fin A, y (cols g)) = 1
    rw [sum_reindex_goods cols]
    exact hy.2.1
  · change (∑ g : Fin A, p (cols g) * y (cols g)) ≤ 1
    rw [sum_reindex_goods cols (fun g => p g*y g)]
    exact hy.2.2

/-- Own-bundle utility is invariant under the same row and column
permutations. The same identity works for any comparison row `j`. -/
theorem crossValue_reindex (rows cols : Fin A ≃ Fin A)
    (u x : Fin A → Fin A → ℝ) (i j : Fin A) :
    crossValue (reindexMarketTable rows cols u)
        (reindexMarketTable rows cols x) i j =
      crossValue u x (rows i) (rows j) := by
  change (∑ g : Fin A, x (rows j) (cols g) * u (rows i) (cols g)) =
    ∑ g : Fin A, x (rows j) g * u (rows i) g
  exact sum_reindex_goods cols
    (fun g => x (rows j) g * u (rows i) g)

/-- Reindexing a comparison bundle preserves its utility. -/
private theorem comparisonValue_reindex (rows cols : Fin A ≃ Fin A)
    (u : Fin A → Fin A → ℝ) (i : Fin A) (y : Fin A → ℝ) :
    (∑ g : Fin A, y (cols g) *
      reindexMarketTable rows cols u i g) =
      ∑ g : Fin A, y g * u (rows i) g := by
  change (∑ g : Fin A, y (cols g) * u (rows i) (cols g)) =
    ∑ g : Fin A, y g * u (rows i) g
  exact sum_reindex_goods cols (fun g => y g * u (rows i) g)

/-- The universal budget comparison survives any row and column naming. -/
theorem hzApproxBestResponse_reindex (rows cols : Fin A ≃ Fin A)
    (ζ : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hbest : IsHZApproxBestResponse ζ u x p) :
    IsHZApproxBestResponse ζ
      (reindexMarketTable rows cols u)
      (reindexMarketTable rows cols x)
      (reindexMarketPrices cols p) := by
  intro i y hy
  let yOld : Fin A → ℝ := fun g => y (cols.symm g)
  have hOld : IsHZBudgetBundle p yOld := by
    have h := hzBudgetBundle_reindex cols.symm
      (reindexMarketPrices cols p) y hy
    have hBack : reindexMarketPrices cols.symm (reindexMarketPrices cols p)=p := by
      funext g
      exact congrArg p (cols.apply_symm_apply g)
    rw [hBack] at h
    exact h
  have hutil := comparisonValue_reindex rows cols u i yOld
  have hsame : (fun g => yOld (cols g)) = y := by
    funext g
    simp [yOld]
  simp only [yOld, Equiv.symm_apply_apply] at hutil
  rw [hutil, crossValue_reindex]
  exact hbest (rows i) yOld hOld

/-- The exact zero-value expenditure restriction is invariant under
permutation; the pointwise form makes the filtered-sum transport explicit. -/
theorem noZeroValueExpenditure_reindex (rows cols : Fin A ≃ Fin A)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hx : ∀ i g, 0 ≤ x i g) (hp : ∀ g, 0 ≤ p g)
    (hzero : NoZeroValueExpenditure u x p) :
    NoZeroValueExpenditure
      (reindexMarketTable rows cols u)
      (reindexMarketTable rows cols x)
      (reindexMarketPrices cols p) := by
  apply (noZeroValueExpenditure_iff_pointwise
    (reindexMarketTable rows cols u)
    (reindexMarketTable rows cols x)
    (reindexMarketPrices cols p)
    (fun i g => hx (rows i) (cols g))
    (fun g => hp (cols g))).2
  intro i g hval
  exact (noZeroValueExpenditure_iff_pointwise u x p hx hp).1 hzero
    (rows i) (cols g) hval

/-- A complete restricted HZ answer can be renamed to any deterministic
buyer and good order. -/
theorem restrictedApproxHZ_reindex (rows cols : Fin A ≃ Fin A)
    (ζ : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (h : IsRestrictedApproxHZ ζ u x p) :
    IsRestrictedApproxHZ ζ
      (reindexMarketTable rows cols u)
      (reindexMarketTable rows cols x)
      (reindexMarketPrices cols p) := by
  rcases h with ⟨hx, hp, hzeroPrice, hspend, hbest, hzeroSpend⟩
  refine ⟨matching_reindex rows cols x hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    exact hp (cols g)
  · obtain ⟨g, hg⟩ := hzeroPrice
    exact ⟨cols.symm g, by simpa [reindexMarketPrices] using hg⟩
  · intro i
    rw [matchingSpending_reindex]
    exact hspend (rows i)
  · exact hzApproxBestResponse_reindex rows cols ζ u x p hbest
  · exact noZeroValueExpenditure_reindex rows cols u x p hx.1 hp hzeroSpend

end FairDivision.FE.Hardness
