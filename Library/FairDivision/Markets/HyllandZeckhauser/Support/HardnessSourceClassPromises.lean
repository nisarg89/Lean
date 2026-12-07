import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedClassIIIUtility

/-!
# Finite source-class promises for the restricted-HZ hard market

These predicates state the reference, floor-buyer, lower-link, and
upper/wire-buyer valuation and supply features used by the manuscript's
utility-gap proof. The external restricted-HZ hardness construction must
produce markets satisfying `SourceClassCovered`; this file does not
assert that it does.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A source reference-anchor group has one indicator valuation row
and no more than two-thirds as many goods as agents. -/
def SourceReferenceClass {n : ℕ} (u : Fin n → Fin n → ℝ)
    (i : Fin n) : Prop :=
  ∃ S G : Finset (Fin n),
    i ∈ S ∧
    (∀ r ∈ S, ∀ h : Fin n, u r h = if h ∈ G then 1 else 0) ∧
    (G.card : ℝ) ≤ (S.card : ℝ) * (2 / 3 : ℝ)

/-- A class-(i) floor-buyer group is identical, is dominated by its
reference anchor plus low/middle goods, and has the quarter-supply
promise on those goods. -/
def SourceClassI {n : ℕ} (u : Fin n → Fin n → ℝ)
    (i : Fin n) : Prop :=
  ∃ C Sref G L : Finset (Fin n),
    i ∈ C ∧ Sref.Nonempty ∧
    (∀ r ∈ C, ∀ h : Fin n, u r h = u i h) ∧
    (∀ h : Fin n,
      u i h ≤ (if h ∈ G then (1 : ℝ) else 0) +
        (if h ∈ L then (1 : ℝ) else 0)) ∧
    (∀ r ∈ Sref, ∀ h : Fin n,
      u r h = if h ∈ G then 1 else 0) ∧
    (G.card : ℝ) ≤ (Sref.card : ℝ) * (2 / 3 : ℝ) ∧
    (L.card : ℝ) ≤ (C.card : ℝ) / 4

/-- A class-(ii) lower-link buyer is pointwise dominated by a
corresponding class-(i) buyer. -/
def SourceClassII {n : ℕ} (u : Fin n → Fin n → ℝ)
    (i : Fin n) : Prop :=
  ∃ b : Fin n, (∀ h : Fin n, u i h ≤ u b h) ∧ SourceClassI u b

/-- A class-(iii) upper/wire-buyer population is identical, has
high-good value at most one and other value at most one half, and its
high-good supply is at most half its population. -/
def SourceClassIII {n : ℕ} (u : Fin n → Fin n → ℝ)
    (i : Fin n) : Prop :=
  ∃ C H : Finset (Fin n),
    i ∈ C ∧
    (∀ r ∈ C, ∀ h : Fin n, u r h = u i h) ∧
    (∀ r ∈ C, ∀ h : Fin n,
      u r h ≤ if h ∈ H then (1 : ℝ) else 1 / 2) ∧
    (H.card : ℝ) ≤ (C.card : ℝ) / 2

/-- The finite class coverage used in the utility-gap argument. The
external source construction must prove this promise for every market
it outputs. -/
def SourceClassCovered {n : ℕ} (u : Fin n → Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    SourceReferenceClass u i ∨ SourceClassI u i ∨
      SourceClassII u i ∨ SourceClassIII u i

end FairDivision.FE.Hardness
