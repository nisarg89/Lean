import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource

/-!
# StrongSperner source for the Pure-Circuit PPAD-hardness reduction

This is the mathematical answer relation in DFHM §3.1. It records the
variable-dimensional, unary-side-length source actually needed by §3.2.
The GameTheory dependency proves PPAD-completeness of a different,
two-dimensional succinct grid relation; the word-level dimension-changing
reduction between them remains an explicit obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A variable-dimensional StrongSperner labeling on the grid `[M]^N`.
The paper indexes coordinates from 1; `Fin M` indexes them from 0. -/
structure StrongSpernerLabel (N M : ℕ) where
  side_ge_two : 2 ≤ M
  label : (Fin N → Fin M) → Fin N → Bool
  lower_boundary : ∀ x i, (x i).val = 0 → label x i = true
  upper_boundary : ∀ x i, (x i).val = M - 1 → label x i = false

namespace StrongSpernerLabel

variable {N M K : ℕ} (S : StrongSpernerLabel N M)

/-- The paper's `ℓ∞` distance-at-most-one condition, written without
subtraction on natural-number grid coordinates. -/
def IsCluster (points : Fin K → Fin N → Fin M) : Prop :=
  ∀ a b i, (points a i).val ≤ (points b i).val + 1 ∧
    (points b i).val ≤ (points a i).val + 1

/-- Every coordinate sign occurs among the labels of the points. -/
def CoversSigns (points : Fin K → Fin N → Fin M) : Prop :=
  ∀ i sign, ∃ k, S.label (points k) i = sign

/-- An answer to StrongSperner, allowing the paper's intermediate collection
of all good copies before extracting a fixed-size output list. -/
def IsSolution (points : Fin K → Fin N → Fin M) : Prop :=
  IsCluster points ∧ S.CoversSigns points

end StrongSpernerLabel
end FairDivision.FE.Hardness
