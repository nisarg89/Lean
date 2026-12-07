import FairDivision.Markets.Matching.HardnessMatchingBasics

/-!
# Averaging envy over identical agents

The robust hardness proof repeatedly averages the envy inequalities of a
population of agents with the same valuation. This lemma isolates that
finite-sum step; later modules supply the population-specific good-supply
bounds from the constructed market.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An agent's own bundle has the same value to every member of an
identical-valuation population. -/
theorem crossValue_identicalRows {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (i j b : Fin A)
    (hrows : ∀ g, w i g = w j g) :
    crossValue w x i b = crossValue w x j b := by
  unfold crossValue
  apply Finset.sum_congr rfl
  intro g _
  rw [hrows g]

/-- Summing the envy inequalities of an identical-valuation group gives
the paper's population-average utility bound without division. -/
theorem identicalGroup_ownValue_le_total {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e : ℝ)
    (hEF : AdditiveEF e w x)
    (S : Finset (Fin A)) (i : Fin A)
    (hrows : ∀ j ∈ S, ∀ g, w i g = w j g) :
    (S.card : ℝ) * crossValue w x i i ≤
      (∑ j ∈ S, crossValue w x j j) + (S.card : ℝ) * e := by
  have hsum :
      (∑ j ∈ S, crossValue w x i i) ≤
        ∑ j ∈ S, (crossValue w x j j + e) := by
    apply Finset.sum_le_sum
    intro j hj
    have hsame := crossValue_identicalRows w x i j i (hrows j hj)
    have henvy := hEF j i
    rw [← hsame] at henvy
    linarith
  simpa only [Finset.sum_const, nsmul_eq_mul,
    Finset.sum_add_distrib] using hsum

/-- If the identical group's total realized utility is at most its size
times `b`, then every member's realized utility is at most `b+e`. -/
theorem identicalGroup_ownValue_le {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e b : ℝ)
    (hEF : AdditiveEF e w x)
    (S : Finset (Fin A)) (hS : S.Nonempty) (i : Fin A)
    (hrows : ∀ j ∈ S, ∀ g, w i g = w j g)
    (htotal : (∑ j ∈ S, crossValue w x j j) ≤ (S.card : ℝ) * b) :
    crossValue w x i i ≤ b + e := by
  have hbound := identicalGroup_ownValue_le_total w x e hEF S i hrows
  have hcard : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hS
  nlinarith


/-- A population of agents with identical valuations bounds the value of
*every* bundle by the group's average realized utility plus the envy error.
This is the form used for the added reference agents and source reference
groups in the expanded-market proof. -/
theorem identicalGroup_crossValue_le {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e b : ℝ)
    (hEF : AdditiveEF e w x)
    (S : Finset (Fin A)) (hS : S.Nonempty) (i j : Fin A)
    (hrows : ∀ r ∈ S, ∀ g, w i g = w r g)
    (htotal : (∑ r ∈ S, crossValue w x r r) ≤ (S.card : ℝ) * b) :
    crossValue w x i j ≤ b + e := by
  have hsum :
      (S.card : ℝ) * crossValue w x i j ≤
        (∑ r ∈ S, crossValue w x r r) + (S.card : ℝ) * e := by
    have henvy :
        (∑ r ∈ S, crossValue w x i j) ≤
          ∑ r ∈ S, (crossValue w x r r + e) := by
      apply Finset.sum_le_sum
      intro r hr
      have hsame := crossValue_identicalRows w x i r j (hrows r hr)
      have hr' := hEF r j
      rw [← hsame] at hr'
      linarith
    simpa only [Finset.sum_const, nsmul_eq_mul,
      Finset.sum_add_distrib] using henvy
  have hcard : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hS
  nlinarith

end FairDivision.FE.Hardness
