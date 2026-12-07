import FairDivision.Markets.FiniteAllocations.DivisibleBudgetRow
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Upper hemicontinuity of the compact budget correspondence

The graph of feasible price-bundle pairs is closed and all bundles lie in the
same compact at-most-mass row polytope. Projection of the closed bad-bundle
set therefore proves upper hemicontinuity.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The budget-feasible row correspondence is upper hemicontinuous. -/
theorem divisibleBudgetRow_upperHemicontinuous
    (m : ℕ) (q budget : ℝ) (hq : 0 ≤ q) :
    UpperHemicontinuous (fun p : Fin m → ℝ =>
      divisibleBudgetRow m q budget p) := by
  letI : CompactSpace (divisibleAtMostRow m q) :=
    isCompact_iff_compactSpace.mp (divisibleAtMostRow_isCompact m q hq)
  apply upperHemicontinuous_iff_isOpen_preimage_Iic.mpr
  intro u hu
  change IsOpen {p : Fin m → ℝ | divisibleBudgetRow m q budget p ⊆ u}
  let bad : Set ((Fin m → ℝ) × (divisibleAtMostRow m q)) :=
    {t | t.2.1 ∈ divisibleBudgetRow m q budget t.1 ∧ t.2.1 ∉ u}
  have hmap : Continuous (fun t : (Fin m → ℝ) × (divisibleAtMostRow m q) =>
      (t.1, t.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hgraph : IsClosed {t : (Fin m → ℝ) × (divisibleAtMostRow m q) |
      t.2.1 ∈ divisibleBudgetRow m q budget t.1} :=
    (divisibleBudgetRow_closedGraph m q budget).preimage hmap
  have hnotu : IsClosed {t : (Fin m → ℝ) × (divisibleAtMostRow m q) |
      t.2.1 ∉ u} := by
    exact hu.isClosed_compl.preimage
      (continuous_subtype_val.comp continuous_snd)
  have hbad : IsClosed bad := hgraph.inter hnotu
  have hproj : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace bad hbad
  have heq : {p : Fin m → ℝ | divisibleBudgetRow m q budget p ⊆ u} =
      (Prod.fst '' bad)ᶜ := by
    ext p
    constructor
    · intro hp hmem
      rcases hmem with ⟨⟨p', z⟩, hz, rfl⟩
      exact hz.2 (hp hz.1)
    · intro hp z hz
      by_contra hzu
      apply hp
      refine ⟨(p, ⟨z, hz.1⟩), ?_, rfl⟩
      exact ⟨hz, hzu⟩
  rw [heq]
  exact hproj.isOpen_compl

end FairDivision.FE
