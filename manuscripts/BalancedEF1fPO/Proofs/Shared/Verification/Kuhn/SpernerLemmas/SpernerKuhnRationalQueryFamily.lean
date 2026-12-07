import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalLabelQuery
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnRationalLabelBridge

/-!
# Exact rational FE query outputs as one coherent Kuhn coloring

A family of exact rational QP-and-signed-slot outputs at the grid vertices
feeds the manuscript's deterministic first-minimum label formula. If those
labels satisfy the proved support condition, they define one proper top
Sperner coloring and hence all nested face colorings used by the directed
door graph. This module is a semantic bridge only: choosing the exact query
outputs, serializing them, and proving one uniform polynomial-time oracle
remain separate.

The coherent query-family and its focused axiom audit compile.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open FairDivision.Optimization

/-- At each rational lattice point, store the manuscript's exact QP optimum
and signed-slot optimum. The `label` is derived deterministically from these
outputs, rather than supplied as unrelated coloring data. -/
structure SpernerRationalGridQueryFamily {d q m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho eps lam M₀ : ℚ) where
  query : ∀ p : Pt d q,
    SpernerRationalLabelQuery v rho eps lam M₀
      (kuhnRationalGridPoint p)

/-- The query family's deterministic top-grid label. -/
def SpernerRationalGridQueryFamily.color {d q m : ℕ}
    {v : Fin (d + 1) → Fin m → ℚ}
    {rho eps lam M₀ : ℚ}
    (F : SpernerRationalGridQueryFamily (d := d) (q := q) v rho eps lam M₀)
    (hmn : d + 1 ≤ m) (gamma delta : ℚ)
    (p : Pt d q) : Fin (d + 1) :=
  (F.query p).label (Nat.succ_pos d) hmn gamma delta

/-- Under the manuscript's existing H/K support margin, every exact
rational query output selects a strictly positive grid coordinate. This
applies `SpernerRationalLabelQuery.support` pointwise; it does not choose or
compute the QP/flow outputs. -/
theorem SpernerRationalGridQueryFamily.support_of_margin {d q m : ℕ}
    (hq : 0 < q) (hmn : d + 1 ≤ m)
    (v : Fin (d + 1) → Fin m → ℚ)
    (V rho gamma eps delta lam M₀ : ℚ)
    (hV : 0 ≤ V) (hitem : ∀ a g, |v a g| ≤ V)
    (hrho : 0 ≤ rho) (hgamma : 0 ≤ gamma)
    (hrhoUpper : ((d + 1 : ℕ) : ℚ) * rho < 1)
    (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (F : SpernerRationalGridQueryFamily (d := d) (q := q) v rho eps lam M₀)
    (hM₀ : 0 ≤ M₀)
    (hmargin :
      ((d + 1 - 1 : ℕ) : ℝ) *
          ((eps : ℝ) * pricePrefixBound (d + 1) m (M₀ : ℝ) +
            (rho : ℝ) *
              (2 * (((m / (d + 1) : ℕ) : ℝ) + 1) * (V : ℝ))) +
          4 * (delta : ℝ) <
        (gamma : ℝ) * (1 / (((d + 1 : ℕ) : ℝ)) - (rho : ℝ)) -
          (rho : ℝ) *
            (2 * (((m / (d + 1) : ℕ) : ℝ) + 2) * (V : ℝ))) :
    ∀ p : Pt d q, 0 < p.1 (F.color hmn gamma delta p) := by
  intro p
  let wr : stdSimplex ℝ (Fin (d + 1)) :=
    ⟨realize p, realize_mem_stdSimplex hq p⟩
  have hw : ∀ i, (kuhnRationalGridPoint p i : ℝ) = wr.1 i := by
    intro i
    simp [wr, kuhnRationalGridPoint, realize]
  have hs : wr.1 (F.color hmn gamma delta p) ≠ 0 := by
    simpa only [SpernerRationalGridQueryFamily.color] using
      (SpernerRationalLabelQuery.support
        (Nat.succ_pos d) hmn v V rho gamma eps delta lam M₀
        hV hitem hrho hgamma hrhoUpper heps hdelta
        (kuhnRationalGridPoint p) wr hw (F.query p)
        hM₀ hmargin)
  by_contra hnot
  have hz : p.1 (F.color hmn gamma delta p) = 0 :=
    Nat.eq_zero_of_not_pos hnot
  apply hs
  simp [wr, realize, hz]

/-- A pointwise support result for the exact query outputs is the precise
semantic premise required for a proper top Sperner coloring. The manuscript's
H/K margin and `SpernerRationalLabelQuery.support` discharge this premise
once the rational QP and flow query family is constructed. -/
def SpernerRationalGridQueryFamily.topColoring {d q m : ℕ}
    {v : Fin (d + 1) → Fin m → ℚ}
    {rho eps lam M₀ : ℚ}
    (F : SpernerRationalGridQueryFamily (d := d) (q := q) v rho eps lam M₀)
    (hmn : d + 1 ≤ m) (gamma delta : ℚ)
    (hsupport : ∀ p : Pt d q, 0 < p.1 (F.color hmn gamma delta p)) :
    SpernerColoring d q where
  color := F.color hmn gamma delta
  proper := by
    intro p i hi
    rw [← hi]
    exact hsupport p

/-- Restrict the one top-grid query family coherently to every initial face.
No independent face oracle is introduced. -/
def SpernerRationalGridQueryFamily.nestedColoring {d q m : ℕ}
    {v : Fin (d + 1) → Fin m → ℚ}
    {rho eps lam M₀ : ℚ}
    (F : SpernerRationalGridQueryFamily (d := d) (q := q) v rho eps lam M₀)
    (hmn : d + 1 ≤ m) (gamma delta : ℚ)
    (hsupport : ∀ p : Pt d q, 0 < p.1 (F.color hmn gamma delta p)) :
    KuhnNestedColoring d q :=
  kuhnNestedColoringFromTop (F.topColoring hmn gamma delta hsupport)

/-- Every lower-face color is the same numerical label obtained by querying
the exact rational family at its embedded top-grid point. -/
theorem SpernerRationalGridQueryFamily.nestedColor_eq_query {d q m : ℕ}
    {v : Fin (d + 1) → Fin m → ℚ}
    {rho eps lam M₀ : ℚ}
    (F : SpernerRationalGridQueryFamily (d := d) (q := q) v rho eps lam M₀)
    (hmn : d + 1 ≤ m) (gamma delta : ℚ)
    (hsupport : ∀ p : Pt d q, 0 < p.1 (F.color hmn gamma delta p))
    (j : Fin d) (p : Pt (j.val + 1) q) :
    (((F.nestedColoring hmn gamma delta hsupport).color j).color p).val =
      (F.color hmn gamma delta (kuhnNestedPointAt d j p)).val := by
  exact kuhnNestedColoringFromTop_color_val
    (F.topColoring hmn gamma delta hsupport) j p

end FairDivision.FE
