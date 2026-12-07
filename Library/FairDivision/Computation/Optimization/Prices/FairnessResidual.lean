import FairDivision.Computation.Optimization.Convexity.ScoreMax
import FairDivision.Computation.Optimization.Convexity.PotentialSpread

/-!
# Fairness residuals with private zero comparison items

For a short bundle the manuscript appends a private zero-valued comparison
item. The extrema below implement that convention without changing the
allocation's item set. The residual caps the best one-from-each-bundle
comparison gap by the raw envy gap.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A balanced allocation packaged with its balance proof. -/
abbrev BalancedAllocation (n m : ℕ) :=
  {A : Allocation n m // IsBalanced A}

/-- The least comparison value, including a private zero when the bundle
has the short size. -/
noncomputable def comparisonMin {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℝ) (A : BalancedAllocation n m) (i : Fin n) : ℝ :=
  let X := bundle A.1 i
  let hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  if m % n ≠ 0 ∧ X.card = m / n then min (X.inf' hX u) 0
  else X.inf' hX u

/-- The greatest comparison value, with the same private-zero convention. -/
noncomputable def comparisonMax {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (u : Fin m → ℝ) (A : BalancedAllocation n m) (i : Fin n) : ℝ :=
  let X := bundle A.1 i
  let hX := balanced_bundle_nonempty hn hmn A.1 A.2 i
  if m % n ≠ 0 ∧ X.card = m / n then max (X.sup' hX u) 0
  else X.sup' hX u

/-- Unadjusted envy of agent `i` toward agent `j`. -/
def rawEnvy {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (i j : Fin n) : ℝ :=
  additiveValue v i (bundle A j) - additiveValue v i (bundle A i)

/-- The manuscript's capped residual `f_ij`, using a private zero in short
comparison bundles. -/
noncomputable def fairnessResidual {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n) : ℝ :=
  min (rawEnvy v A.1 i j)
    (rawEnvy v A.1 i j +
      comparisonMin hn hmn (v i) A i -
      comparisonMax hn hmn (v i) A j)

/-- The residual never exceeds the raw envy gap. -/
theorem fairnessResidual_le_rawEnvy {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    fairnessResidual hn hmn v A i j ≤ rawEnvy v A.1 i j := by
  unfold fairnessResidual
  exact min_le_left _ _

end FairDivision.Optimization
