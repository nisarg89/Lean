import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedFromTop

/-!
# Rational FE labels as a top Kuhn coloring

The computational KKM procedure queries rational simplex weights. This
adapter sends a lattice point to its rational barycentric vector, turns any
support-respecting rational label query into a proper top Sperner coloring,
and then restricts that one coloring to all nested faces. Constructing the
manuscript's deterministic label/allocation/polyhedron procedure and proving
its uniform FP bit-time cost are separate obligations.

The rational grid conversion and compatible nested query have focused
standard-axiom audits.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Exact rational barycentric coordinates of a grid point. -/
def kuhnRationalGridPoint {d q : ℕ} (p : Pt d q) : Fin (d + 1) → ℚ :=
  fun i => (p.1 i : ℚ) / q

/-- The rational grid query has nonnegative coordinates and total mass one. -/
theorem kuhnRationalGridPoint_mem_simplex {d q : ℕ} (hq : 0 < q)
    (p : Pt d q) :
    (∀ i, 0 ≤ kuhnRationalGridPoint p i) ∧
      (∑ i, kuhnRationalGridPoint p i) = 1 := by
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  constructor
  · intro i
    unfold kuhnRationalGridPoint
    positivity
  · have hsum : (∑ i, (p.1 i : ℚ)) = (q : ℚ) := by
      exact_mod_cast p.2
    simp only [kuhnRationalGridPoint]
    rw [← Finset.sum_div, hsum]
    exact div_self (ne_of_gt hqQ)

/-- For a positive mesh scale, a rational coordinate is positive exactly
when the corresponding integer grid coordinate is positive. -/
theorem kuhnRationalGridPoint_pos_iff {d q : ℕ} (hq : 0 < q)
    (p : Pt d q) (i : Fin (d + 1)) :
    0 < kuhnRationalGridPoint p i ↔ 0 < p.1 i := by
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  constructor
  · intro h
    by_contra hn
    have hz : p.1 i = 0 := Nat.eq_zero_of_not_pos hn
    simp [kuhnRationalGridPoint, hz] at h
  · intro h
    exact div_pos (by exact_mod_cast h) hqQ

/-- A rational label query satisfying the support promise gives a proper
top-dimensional Sperner coloring on the finite lattice. -/
def kuhnTopColoringOfRationalLabel {d q : ℕ} (hq : 0 < q)
    (label : (Fin (d + 1) → ℚ) → Fin (d + 1))
    (hsupport : ∀ p : Pt d q,
      0 < kuhnRationalGridPoint p (label (kuhnRationalGridPoint p))) :
    SpernerColoring d q where
  color p := label (kuhnRationalGridPoint p)
  proper := by
    intro p i hi
    rw [← hi]
    exact (kuhnRationalGridPoint_pos_iff hq p _).mp (hsupport p)

/-- A single support-respecting rational query induces all compatible
nested-face labels used by the directed Kuhn graph. -/
def kuhnNestedColoringOfRationalLabel {d q : ℕ} (hq : 0 < q)
    (label : (Fin (d + 1) → ℚ) → Fin (d + 1))
    (hsupport : ∀ p : Pt d q,
      0 < kuhnRationalGridPoint p (label (kuhnRationalGridPoint p))) :
    KuhnNestedColoring d q :=
  kuhnNestedColoringFromTop
    (kuhnTopColoringOfRationalLabel hq label hsupport)

/-- Every nested numeric color is exactly the top rational label queried
at the embedded lower-face grid point. -/
theorem kuhnNestedColoringOfRationalLabel_query {d q : ℕ} (hq : 0 < q)
    (label : (Fin (d + 1) → ℚ) → Fin (d + 1))
    (hsupport : ∀ p : Pt d q,
      0 < kuhnRationalGridPoint p (label (kuhnRationalGridPoint p)))
    (j : Fin d) (p : Pt (j.val + 1) q) :
    (((kuhnNestedColoringOfRationalLabel hq label hsupport).color j).color p).val =
      (label (kuhnRationalGridPoint (kuhnNestedPointAt d j p))).val :=
  kuhnNestedColoringFromTop_color_val
    (kuhnTopColoringOfRationalLabel hq label hsupport) j p

end FairDivision.FE
