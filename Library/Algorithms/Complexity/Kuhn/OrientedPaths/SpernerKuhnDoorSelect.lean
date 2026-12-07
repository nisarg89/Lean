import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorSignUnique

/-!
# Computable local selection of oriented Sperner doors

We scan the finite list of facet indices for the positive and negative
signed low-color determinant. Uniqueness means the scan order has no effect
on a cell with a selected door. The scan has not been compiled to a bounded
Boolean gate circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The unique positively oriented door, when one exists. -/
def kuhnPositiveDoor? {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) : Option (Fin (d + 1)) :=
  (List.finRange (d + 1)).find?
    (fun m => decide (0 < kuhnSignedFacet color c m))

/-- The unique negatively oriented door, when one exists. -/
def kuhnNegativeDoor? {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) : Option (Fin (d + 1)) :=
  (List.finRange (d + 1)).find?
    (fun m => decide (kuhnSignedFacet color c m < 0))

/-- A returned positive facet really has positive sign. -/
theorem kuhnPositiveDoor?_sound {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (h : kuhnPositiveDoor? color c = some m) :
    0 < kuhnSignedFacet color c m := by
  have hs := List.find?_some (show
    (List.finRange (d + 1)).find?
      (fun m => decide (0 < kuhnSignedFacet color c m)) = some m from h)
  simpa only [decide_eq_true_eq] using hs

/-- A returned negative facet really has negative sign. -/
theorem kuhnNegativeDoor?_sound {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (h : kuhnNegativeDoor? color c = some m) :
    kuhnSignedFacet color c m < 0 := by
  have hs := List.find?_some (show
    (List.finRange (d + 1)).find?
      (fun m => decide (kuhnSignedFacet color c m < 0)) = some m from h)
  simpa only [decide_eq_true_eq] using hs

/-- Any positive facet is the selected one. -/
theorem kuhnPositiveDoor?_of_positive {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (hm : 0 < kuhnSignedFacet color c m) :
    kuhnPositiveDoor? color c = some m := by
  have hex : (kuhnPositiveDoor? color c).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨m, List.mem_finRange m, by simpa only [decide_eq_true_eq] using hm⟩
  cases hfind : kuhnPositiveDoor? color c with
  | none => simp [hfind] at hex
  | some k =>
      have hk := kuhnPositiveDoor?_sound color c k hfind
      have hkm := kuhnSignedFacet_positive_unique color c k m hk hm
      simpa [hkm] using hfind

/-- Any negative facet is the selected one. -/
theorem kuhnNegativeDoor?_of_negative {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (hm : kuhnSignedFacet color c m < 0) :
    kuhnNegativeDoor? color c = some m := by
  have hex : (kuhnNegativeDoor? color c).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨m, List.mem_finRange m, by simpa only [decide_eq_true_eq] using hm⟩
  cases hfind : kuhnNegativeDoor? color c with
  | none => simp [hfind] at hex
  | some k =>
      have hk := kuhnNegativeDoor?_sound color c k hfind
      have hkm := kuhnSignedFacet_negative_unique color c k m hk hm
      simpa [hkm] using hfind

end FairDivision.FE
