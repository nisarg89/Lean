import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnRecursiveState
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnParityLateral

/-!
# Signed doors in the nested-face state space

Each door records its dimension, containing cell, and facet index. The
signed value uses the same dimension parity on every nested face. This is
an exact mathematical port model; its eventual bit-level circuit is a
separate construction.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A candidate door in a Kuhn cell on a positive-dimensional nested face. -/
abbrev KuhnNestedPort (n q : ℕ) :=
  Σ j : Fin n, Cell (j.val + 1) q × Fin (j.val + 2)

/-- There are finitely many nested candidate doors. -/
theorem finite_kuhnNestedPorts (n q : ℕ) : Finite (KuhnNestedPort n q) := by
  letI : ∀ j : Fin n, Finite (Cell (j.val + 1) q) :=
    fun j => finite_kuhnCells (j.val + 1) q
  infer_instance

/-- Whether a candidate port is a genuine low-color Sperner door. -/
def KuhnNestedColoring.isDoor {n q : ℕ}
    (C : KuhnNestedColoring n q) (p : KuhnNestedPort n q) : Prop :=
  SpernerND.isDoor (C.color p.1).color (facetVerts p.2.1 p.2.2)

/-- The dimension-parity signed incidence of a nested door. -/
def KuhnNestedColoring.signedPort {n q : ℕ}
    (C : KuhnNestedColoring n q) (p : KuhnNestedPort n q) : ℤ :=
  kuhnParitySignedFacet (C.color p.1).color p.2.1 p.2.2

/-- A nested candidate is a genuine door exactly when its signed
incidence is nonzero. -/
theorem KuhnNestedColoring.signedPort_ne_zero_iff_door {n q : ℕ}
    (C : KuhnNestedColoring n q) (p : KuhnNestedPort n q) :
    C.signedPort p ≠ 0 ↔ C.isDoor p := by
  constructor
  · intro h
    change SpernerND.isDoor (C.color p.1).color (facetVerts p.2.1 p.2.2)
    apply (kuhnSignedFacet_ne_zero_iff_door
      (C.color p.1).color p.2.1 p.2.2).mp
    intro hz
    exact h (by simp [KuhnNestedColoring.signedPort,
      kuhnParitySignedFacet, hz])
  · intro hd
    have hdoor : SpernerND.isDoor (C.color p.1).color
        (facetVerts p.2.1 p.2.2) := hd
    have hs := (kuhnSignedFacet_ne_zero_iff_door
      (C.color p.1).color p.2.1 p.2.2).mpr hdoor
    change (-1 : ℤ) ^ (p.1.val + 1) *
      kuhnSignedFacet (C.color p.1).color p.2.1 p.2.2 ≠ 0
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hs

end FairDivision.FE

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A rainbow cell's upward port and its unique lower door have opposite
parity-adjusted incidence signs in a coherent nested coloring. -/
theorem KuhnNestedColoring.vertical_signedPort_opposite {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q)
    (hp : isPanchromatic (C.color j).color c.simplexVerts) :
    ∃ m : Fin (j.val + 2),
      C.isDoor ⟨j, (c, m)⟩ ∧
      C.signedPort ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩ =
        -C.signedPort ⟨j, (c, m)⟩ := by
  let upper : SpernerColoring (j.val + 2) q :=
    C.color ⟨j.val + 1, hj⟩
  have hcol : (kuhnFaceColor upper).color = (C.color j).color := by
    funext p
    exact C.compatible j hj p
  have hpc : isPanchromatic (kuhnFaceColor upper).color c.simplexVerts := by
    simpa only [hcol] using hp
  obtain ⟨m, hm, hs⟩ :=
    kuhnParitySignedFacet_lift_zero_opposite upper c hpc
  refine ⟨m, ?_, ?_⟩
  · change SpernerND.isDoor (C.color j).color (facetVerts c m)
    simpa only [hcol] using hm
  · change kuhnParitySignedFacet upper.color (kuhnFaceLiftCell c) 0 =
      -kuhnParitySignedFacet (C.color j).color c m
    simpa only [hcol] using hs

/-- A successful within-face facet crossing reverses the parity-adjusted
incidence sign on the two corresponding nested ports. -/
theorem KuhnNestedColoring.lateral_signedPort_opposite {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c c' : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (h : kuhnFacetNeighbor? c m = some c') :
    ∃ m' : Fin (j.val + 2),
      facetVerts c m = facetVerts c' m' ∧
      C.signedPort ⟨j, (c', m')⟩ =
        -C.signedPort ⟨j, (c, m)⟩ := by
  obtain ⟨m', hf, hs⟩ :=
    kuhnParitySignedFacet_neighbor_reverse (C.color j).color c c' m h
  exact ⟨m', hf, hs⟩

end FairDivision.FE
