import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.SimplexMap
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRainbowNearRegion
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRationalMesh

/-! A fully labeled Kuhn cell yields an explicit displacement bound at its first vertex. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open CRNT.Analysis.SpernerN SpernerND

def realGridPoint {d q : ℕ} (p : Pt d q) : Fin (d + 1) → ℝ :=
  fun i => kuhnRationalGridPoint p i

theorem realGridPoint_in_simplex {d q : ℕ} (hq : 0 < q) (p : Pt d q) :
    InSimplex (realGridPoint p) := by
  have hs := kuhnRationalGridPoint_mem_simplex hq p
  refine ⟨fun i => by
    change (0 : ℝ) ≤ (kuhnRationalGridPoint p i : ℝ)
    exact_mod_cast hs.1 i, ?_⟩
  change (∑ i, (kuhnRationalGridPoint p i : ℝ)) = 1
  exact_mod_cast hs.2

theorem realGridPoint_cell_distance {d q : ℕ} (hq : 0 < q) (c : Cell d q)
    (k j i : Fin (d + 1)) :
    |realGridPoint (c.vertex k) i - realGridPoint (c.vertex j) i| ≤ 1 / (q : ℝ) := by
  have h := kuhnCell_rational_coord_mesh hq c k j i
  have h' : |kuhnRationalGridPoint (c.vertex k) i - kuhnRationalGridPoint (c.vertex j) i| ≤
      1 / (q : ℚ) := by
    simpa [kuhnRationalGridPoint, SpernerGridVertex.toWeight, kuhnCellFEVertex,
      SpernerGridVertex.ofCRNTPt] using h
  change |(kuhnRationalGridPoint (c.vertex k) i : ℝ) -
    (kuhnRationalGridPoint (c.vertex j) i : ℝ)| ≤ 1 / (q : ℝ)
  have h'' := (Rat.cast_le (K := ℝ)).mpr h'
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h''

theorem grid_residual_at_first_vertex {d q : ℕ} (hq : 0 < q)
    (F : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (hF : ∀ x, InSimplex x → InSimplex (F x)) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x y, InSimplex x → InSimplex y →
      (∀ i, |x i - y i| ≤ 1 / (q : ℝ)) →
      ∀ i, |F x i - F y i| ≤ K / (q : ℝ))
    (top : SpernerColoring d q) (c : Cell d q)
    (hcell : isPanchromatic top.color c.simplexVerts)
    (hl : ∀ p, F (realGridPoint p) (top.color p) ≤ realGridPoint p (top.color p)) :
    ∀ i, |realGridPoint (c.vertex 0) i - F (realGridPoint (c.vertex 0)) i| ≤
      ((d + 1 : ℕ) : ℝ) * ((1 + K) / (q : ℝ)) := by
  let x (j : Fin (d + 1)) := realGridPoint (c.vertex j)
  let r (j i : Fin (d + 1)) := x j i - F (x j) i
  let lab (j : Fin (d + 1)) := top.color (c.vertex j)
  have hs (j : Fin (d + 1)) : InSimplex (x j) := realGridPoint_in_simplex hq (c.vertex j)
  have hc : Function.Surjective lab := kuhnCell_rainbow_vertex_for_color c top.color hcell
  have h0 : ∑ i, r 0 i = 0 := by
    simp only [r, Finset.sum_sub_distrib, (hs 0).2, (hF (x 0) (hs 0)).2, sub_self]
  have hlab (j : Fin (d + 1)) : 0 ≤ r j (lab j) :=
    sub_nonneg.mpr (hl (c.vertex j))
  have hclose (j i : Fin (d + 1)) : |r 0 i - r j i| ≤ (1 + K) / (q : ℝ) := by
    have hA (i : Fin (d + 1)) := realGridPoint_cell_distance hq c 0 j i
    have hB := hLip (x 0) (x j) (hs 0) (hs j) hA i
    have heq : r 0 i - r j i = (x 0 i - x j i) - (F (x 0) i - F (x j) i) := by
      dsimp [r]
      ring
    rw [heq, add_div]
    exact (abs_sub _ _).trans (add_le_add (hA i) hB)
  have hη : 0 ≤ (1 + K) / (q : ℝ) := by positivity
  exact full_labels_bound_residual r lab 0 _ hη h0 hc hlab hclose

end FairDivision.FE.MixedManna.DivisibleMembership
