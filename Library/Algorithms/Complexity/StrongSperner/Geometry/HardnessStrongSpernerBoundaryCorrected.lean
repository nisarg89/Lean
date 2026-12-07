import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerSource
import Mathlib.Tactic

/-!
# Boundary correction for a StrongSperner label circuit

A source labeling circuit may have arbitrary outputs at grid boundary
points. The standard finite correction forces the lower sign to `true`
and the upper sign to `false`, while preserving every interior output.
The left-to-right branch order is important when the grid has one point;
our StrongSperner interface requires at least two points per axis.

This module proves the mathematical promise. Implementing the boundary
comparisons in a Boolean circuit and charging their runtime are separate
source-reduction steps.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Correct one coordinate's label at the two boundary faces. -/
def strongSpernerCorrectedLabel
    {N M : ℕ}
    (raw : (Fin N → Fin M) → Fin N → Bool)
    (x : Fin N → Fin M) (i : Fin N) : Bool :=
  if (x i).val = 0 then true
  else if (x i).val = M - 1 then false
  else raw x i

/-- A raw Boolean labeling becomes a promised StrongSperner instance
by overriding only the two boundary values. -/
def strongSpernerOfRaw
    {N M : ℕ} (hM : 2 ≤ M)
    (raw : (Fin N → Fin M) → Fin N → Bool) :
    StrongSpernerLabel N M where
  side_ge_two := hM
  label := strongSpernerCorrectedLabel raw
  lower_boundary := by
    intro x i hlow
    simp [strongSpernerCorrectedLabel, hlow]
  upper_boundary := by
    intro x i hupp
    have hne : (x i).val ≠ 0 := by omega
    simp only [strongSpernerCorrectedLabel,if_neg hne,if_pos hupp]

/-- The correction agrees with the original circuit strictly between the
lower and upper boundary faces. -/
theorem strongSpernerOfRaw_interior
    {N M : ℕ} (hM : 2 ≤ M)
    (raw : (Fin N → Fin M) → Fin N → Bool)
    (x : Fin N → Fin M) (i : Fin N)
    (hlow : 0 < (x i).val)
    (hupp : (x i).val < M - 1) :
    (strongSpernerOfRaw hM raw).label x i = raw x i := by
  have hne0 : (x i).val ≠ 0 := by omega
  have hneU : (x i).val ≠ M - 1 := by omega
  simp [strongSpernerOfRaw, strongSpernerCorrectedLabel,
    hne0, hneU]

/-- A corrected label has the lower sign even if the raw circuit returns
the opposite value there. -/
theorem strongSpernerOfRaw_lower
    {N M : ℕ} (hM : 2 ≤ M)
    (raw : (Fin N → Fin M) → Fin N → Bool)
    (x : Fin N → Fin M) (i : Fin N)
    (h : (x i).val = 0) :
    (strongSpernerOfRaw hM raw).label x i = true :=
  (strongSpernerOfRaw hM raw).lower_boundary x i h

/-- A corrected label has the upper sign independently of the raw
circuit's boundary behavior. -/
theorem strongSpernerOfRaw_upper
    {N M : ℕ} (hM : 2 ≤ M)
    (raw : (Fin N → Fin M) → Fin N → Bool)
    (x : Fin N → Fin M) (i : Fin N)
    (h : (x i).val = M - 1) :
    (strongSpernerOfRaw hM raw).label x i = false :=
  (strongSpernerOfRaw hM raw).upper_boundary x i h

end FairDivision.FE.Hardness
