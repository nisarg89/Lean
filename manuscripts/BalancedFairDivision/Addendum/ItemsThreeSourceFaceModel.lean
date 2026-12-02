import BalancedFairDivision.Addendum.CakeFavoriteSource

/-! Full-label faces of the equal-length cake source. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSourceFaces

open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource

/-- Each label appears at some slot in the face. -/
def FullLabels {n : ℕ} (F : Finset (Vertex n)) : Prop :=
  ∀ label : Fin n, ∃ slot : Slot n, (label, slot) ∈ F

/-- An allowed source face with all labels, ordered by inclusion. -/
abbrev AllowedFace (n : ℕ) := {F : Finset (Vertex n) // Allowed F ∧ FullLabels F}

noncomputable instance (n : ℕ) : Fintype (AllowedFace n) := Fintype.ofFinite _

end FairDivision.BF.Addendum.ItemsThreeSourceFaces
