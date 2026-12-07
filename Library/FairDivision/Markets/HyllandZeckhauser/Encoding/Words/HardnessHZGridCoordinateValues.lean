import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Arithmetic values represented by HZ grid coordinates

These are the original coordinate definitions, owned once so the generic
witness codec does not import equilibrium or rounding-validity proofs.
The rounding proof facades reexport these unchanged definitions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The rational matching recovered from an integer transportation table. -/
noncomputable def hzRoundedAllocation {A : ℕ} (Q : ℕ)
    (C : Fin A → Fin A → ℕ) (i g : Fin A) : ℝ :=
  (C i g : ℝ) / Q

/-- The source paper's lower `Q`-grid price. -/
noncomputable def hzDownwardPrice (Q : ℕ) (p : ℝ) : ℝ :=
  (⌊(Q : ℝ) * p⌋₊ : ℝ) / Q

end FairDivision.FE.Hardness
