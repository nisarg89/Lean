import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRawRouting
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorSignUnique
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor

/-!
# Uniqueness of a lateral directed move

The negative ordinary door is unique, and its finite geometric neighbor is
a function. Hence a cell has at most one lateral outgoing target. This is
one component of global directed graph outdegree one.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Two negative-door lateral moves from one cell have the same target. -/
theorem KuhnNestedColoring.negative_lateral_target_unique {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c c₁ c₂ : Cell (j.val + 1) q)
    (m₁ m₂ : Fin (j.val + 2))
    (hneg₁ : C.rawSignedPort ⟨j, (c, m₁)⟩ < 0)
    (hneg₂ : C.rawSignedPort ⟨j, (c, m₂)⟩ < 0)
    (hn₁ : kuhnFacetNeighbor? c m₁ = some c₁)
    (hn₂ : kuhnFacetNeighbor? c m₂ = some c₂) :
    c₁ = c₂ := by
  have hm : m₁ = m₂ :=
    kuhnSignedFacet_negative_unique (C.color j).color c m₁ m₂ hneg₁ hneg₂
  rw [hm] at hn₁
  exact Option.some.inj (hn₁.symm.trans hn₂)

/-- Two negative-door moves entering one cell laterally have the same source. -/
theorem KuhnNestedColoring.negative_lateral_source_unique {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c c₁ c₂ : Cell (j.val + 1) q)
    (m₁ m₂ : Fin (j.val + 2))
    (hneg₁ : C.rawSignedPort ⟨j, (c₁, m₁)⟩ < 0)
    (hneg₂ : C.rawSignedPort ⟨j, (c₂, m₂)⟩ < 0)
    (hn₁ : kuhnFacetNeighbor? c₁ m₁ = some c)
    (hn₂ : kuhnFacetNeighbor? c₂ m₂ = some c) :
    c₁ = c₂ := by
  obtain ⟨k₁, hf₁, hp₁⟩ :=
    C.lateral_rawSignedPort_opposite j c₁ c m₁ hn₁
  obtain ⟨k₂, hf₂, hp₂⟩ :=
    C.lateral_rawSignedPort_opposite j c₂ c m₂ hn₂
  have hpos₁ : 0 < C.rawSignedPort ⟨j, (c, k₁)⟩ := by
    rw [hp₁]
    omega
  have hpos₂ : 0 < C.rawSignedPort ⟨j, (c, k₂)⟩ := by
    rw [hp₂]
    omega
  have hk : k₁ = k₂ :=
    kuhnSignedFacet_positive_unique (C.color j).color c k₁ k₂ hpos₁ hpos₂
  have hne₁ : c ≠ c₁ := (kuhnFacetNeighbor?_sound c₁ c m₁ hn₁).1
  have hne₂ : c ≠ c₂ := (kuhnFacetNeighbor?_sound c₂ c m₂ hn₂).1
  have hr₁ : kuhnFacetNeighbor? c k₁ = some c₁ :=
    kuhnFacetNeighbor?_complete c c₁ k₁ m₁ hf₁.symm hne₁.symm
  have hr₂ : kuhnFacetNeighbor? c k₂ = some c₂ :=
    kuhnFacetNeighbor?_complete c c₂ k₂ m₂ hf₂.symm hne₂.symm
  rw [hk] at hr₁
  exact Option.some.inj (hr₁.symm.trans hr₂)

end FairDivision.FE
