import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# One positive rational margin for a finite family

This is the elementary compactness step in the FE Section 5 strict-face
LP: finitely many positive rational slacks admit one common positive
margin no larger than one.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A nonempty finite family of positive rational numbers has a common
positive lower bound in `[0,1]`. -/
theorem exists_finite_positive_common_margin
    {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℚ) (hf : ∀ i, 0 < f i) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 1 ∧ ∀ i, t ≤ f i := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset I) f
      ⟨i, Finset.mem_univ i⟩
  refine ⟨min 1 (f i₀), lt_min (by norm_num) (hf i₀),
    min_le_left _ _, ?_⟩
  intro j
  exact (min_le_right _ _).trans (hmin j (Finset.mem_univ j))

end FairDivision.FE
